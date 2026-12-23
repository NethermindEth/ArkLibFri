/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi
-/
module

public import ArkLib.Interactive.Choreo.RunDistribution
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Honest

/-! # ZOOK: the sumcheck rounds of the script under uniform challenges

The loop of the script of the zero-knowledge sumcheck (Construction 6.4 of [CFW26]) samples one
challenge in each round, and the prover's state is the state of the round before with one more
fold. The honest execution of `ZeroKnowledge/Sumcheck.lean` samples all challenges at once and
computes the round polynomials with `honestRounds`. This module proves that the two agree.

## Main statements

* `honestRounds_elim0`: the polynomial of round `i` of `honestRounds` is the honest round
  polynomial at the first `i` challenges.
* `runRounds_sumcheckRound`: under uniform challenges, the joint run of the first `n` rounds is a
  function (`afterRounds`) of a uniform tuple of challenges, except for the running verdict.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo OracleComp
open scoped RightActions

section Rounds
variable {R M St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a dₘ dₛ r : ℕ} {Ch : Set R}

/-- Equal prefixes of the challenges give equal round polynomials. -/
theorem honestRoundPoly_congr (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (st : St) (ε : R) {j j' : ℕ} (h : j = j') (γ : Fin j → R)
    (γ' : Fin j' → R) (h_γ : ∀ i, γ i = γ' (Fin.cast h i)) (w : FoldedWitness R ℓ a dₘ dₛ r) :
    honestRoundPoly m sl slₐ st ε γ w = honestRoundPoly m sl slₐ st ε γ' w := by
  subst h
  obtain rfl : γ = γ' := funext h_γ
  rfl

/-- The challenges before round `i`. -/
abbrev before {n : ℕ} (γ : Fin n → Ch) (i : Fin n) : Fin i → Ch :=
  fun k ↦ γ (Fin.castLE i.2.le k)

/-- The honest polynomial of round `i`, from the first `i` challenges. -/
def roundPoly (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (st : St)
    (ε : Ch) (w : FoldedWitness R ℓ a dₘ dₛ r) {n : ℕ} (γ : Fin n → Ch) (i : Fin n) :
    UniPoly M dₛ :=
  honestRoundPoly m sl slₐ st (ε : R) (fun k ↦ (before γ i k : R)) (foldAll i w (before γ i))

/-- The polynomial of a round of `honestRounds`, in closed form. -/
theorem honestRounds_apply (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (st : St) (ε : Ch) : ∀ (n : ℕ) {j : ℕ} (γ' : Fin j → Ch) (w : FoldedWitness R ℓ a dₘ dₛ r)
      (γ : Fin n → Ch) (i : Fin n),
      honestRounds m sl slₐ st ε n γ' w γ i =
        honestRoundPoly m sl slₐ st (ε : R)
          (fun k : Fin (j + i) ↦ ((Fin.append γ' (before γ i) k : Ch) : R))
          (foldAll i w (before γ i))
  | 0, _, _, _, _, i => i.elim0
  | n + 1, j, γ', w, γ, i => by
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · refine honestRoundPoly_congr m sl slₐ st (ε : R) (Nat.add_zero j).symm _ _ (fun i ↦ ?_) w
        exact congrArg Subtype.val (Fin.append_left γ' (before γ 0) i).symm
      · rw [honestRounds, Fin.cons_succ, honestRounds_apply m sl slₐ st ε n]
        refine honestRoundPoly_congr m sl slₐ st (ε : R) (by simp; omega) _ _ (fun k ↦ ?_) _
        rw [append_snoc_eq γ' (γ 0) (before (Fin.tail γ) i) (by omega)]
        refine congrArg (fun c : Fin (i + 1) → Ch ↦ ((Fin.append γ' c (Fin.cast _ k) : Ch) : R)) ?_
        funext k'
        refine Fin.cases rfl (fun k'' ↦ rfl) k'

/-- From round `0` on, `honestRounds` gives the polynomials `roundPoly`. -/
theorem honestRounds_elim0 (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (st : St) (ε : Ch) (n : ℕ) (w : FoldedWitness R ℓ a dₘ dₛ r) (γ : Fin n → Ch) :
    honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ = roundPoly m sl slₐ st ε w γ := by
  funext i
  rw [honestRounds_apply]
  refine honestRoundPoly_congr m sl slₐ st (ε : R) (Nat.zero_add _) _ _ (fun k ↦ ?_) _
  have h := Fin.append_right (Fin.elim0 : Fin 0 → Ch) (before γ i) (Fin.cast (Nat.zero_add _) k)
  rw [← h]
  exact congrArg (fun z ↦ ((Fin.append (Fin.elim0 : Fin 0 → Ch) (before γ i) z : Ch) : R))
    (Fin.ext (by simp))
end Rounds

section Loop
variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  {K ℓ a dₘ dₛ r : ℕ} {Ch : Set R} [SampleableType Ch]

omit [Ring R] in
/-- A uniform tuple is a uniform shorter tuple followed by a uniform last entry. -/
theorem uniformSample_snoc (n : ℕ) :
    ($ᵗ (Fin (n + 1) → Ch) : ProbComp _) =ᵈ
      (do let γ ← $ᵗ (Fin n → Ch); let g ← $ᵗ Ch; pure (Fin.snoc γ g : Fin (n + 1) → Ch)) := by
  refine (SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := fun (γ : Fin n → Ch) (g : Ch) ↦ (Fin.snoc γ g : Fin (n + 1) → Ch)) ?_).symm
  refine ⟨fun a b hab ↦ ?_, fun v ↦ ⟨(Fin.init v, v (Fin.last n)), Fin.snoc_init_self v⟩⟩
  obtain ⟨w₁, x₁⟩ := a
  obtain ⟨w₂, x₂⟩ := b
  simp only [Function.uncurry_apply_pair] at hab
  have hw : w₁ = w₂ := by simpa using congrArg Fin.init hab
  have hx : x₁ = x₂ := by simpa using congrArg (fun v ↦ v (Fin.last n)) hab
  rw [hw, hx]

omit [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] in
/-- The joint run of one sumcheck round under a uniform challenge. -/
theorem withDraw_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (j : ℕ) (μ : M) (st : St) (ε : Ch) (γ : Fin j → Ch)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) (w : FoldedWitness R ℓ a dₘ dₛ r)
    (ok : Bool) :
    withDraw (roles := oracleRoles) (uniformDraw (roundProtocolSpec M Ch dₛ))
      ((sumcheckRound (ι := ι) («Σ» := «Σ») m sl slₐ j ((μ, st, ε), γ)).jointRunAux w y ok) = (do
      let g ← $ᵗ Ch
      let h := honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) w
      let out := (((h.eval (g : R), st, ε), (Fin.snoc γ g : Fin (j + 1) → Ch)), y)
      pure ⟨⟨h, g, ⟨⟩⟩, (out, foldWitness (g : R) w),
        if ok && decide (h.eval (0 : R) + h.eval (1 : R) = μ) then some out else none⟩) := by
  simp only [sumcheckRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_check, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure,
    withDraw_bind, withDraw_pure, withDraw_uniformDraw_message,
    withDraw_uniformDraw_drawRootChal, bind_assoc,
    VerifierComp.eval_monadPure, List.all_nil,
    Bool.and_true]
  rfl

end Loop

section Loop
variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a dₘ dₛ r : ℕ} {Ch : Set R}

/-- The claim after the rounds with the polynomials `h` and the challenges `γ`: the value of the
last polynomial at the last challenge. -/
def claimAfter {n : ℕ} (μ : M) (h : Fin n → UniPoly M dₛ) (γ : Fin n → Ch) : M :=
  match n with
  | 0 => μ
  | n + 1 => (h (Fin.last n)).eval (γ (Fin.last n) : R)

omit [Ring R] in
/-- One more challenge does not change the challenges before an earlier round. -/
theorem before_castSucc {n : ℕ} (γ : Fin n → Ch) (g : Ch) (i : Fin n) :
    before (Fin.snoc γ g : Fin (n + 1) → Ch) i.castSucc = before γ i := by
  funext k
  exact Fin.snoc_castSucc (α := fun _ ↦ Ch) g γ (Fin.castLE i.2.le k)

omit [Ring R] in
/-- The challenges before the last round are all the others. -/
theorem before_last {n : ℕ} (γ : Fin n → Ch) (g : Ch) :
    before (Fin.snoc γ g : Fin (n + 1) → Ch) (Fin.last n) = γ := by
  funext k
  exact Fin.snoc_castSucc (α := fun _ ↦ Ch) g γ k

/-- Folding along one more challenge is one more fold. -/
theorem foldAll_snoc : ∀ (n : ℕ) (w : FoldedWitness R ℓ a dₘ dₛ r) (γ : Fin n → Ch) (g : Ch),
    foldAll (n + 1) w (Fin.snoc γ g : Fin (n + 1) → Ch) = foldWitness (g : R) (foldAll n w γ)
  | 0, w, γ, g => rfl
  | n + 1, w, γ, g => by
      have h₀ : (Fin.snoc γ g : Fin (n + 2) → Ch) 0 = γ 0 :=
        Fin.snoc_castSucc (α := fun _ ↦ Ch) g γ 0
      have h₁ : Fin.tail (Fin.snoc γ g : Fin (n + 2) → Ch) = Fin.snoc (Fin.tail γ) g := by
        funext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · change (Fin.snoc γ g : Fin (n + 2) → Ch) (Fin.last n).succ = _
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
        · change (Fin.snoc γ g : Fin (n + 2) → Ch) i.castSucc.succ = _
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          rfl
      change foldAll (n + 1) (foldWitness ((Fin.snoc γ g : Fin (n + 2) → Ch) 0 : R) w)
        (Fin.tail (Fin.snoc γ g : Fin (n + 2) → Ch)) =
          foldWitness (g : R) (foldAll n (foldWitness (γ 0 : R) w) (Fin.tail γ))
      rw [h₀, h₁]
      exact foldAll_snoc n _ _ _

/-- The round polynomials with one more challenge. -/
theorem roundPoly_snoc (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (st : St) (ε : Ch) (w : FoldedWitness R ℓ a dₘ dₛ r) {n : ℕ} (γ : Fin n → Ch) (g : Ch) :
    roundPoly m sl slₐ st ε w (Fin.snoc γ g : Fin (n + 1) → Ch) =
      Fin.snoc (roundPoly m sl slₐ st ε w γ)
        (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) (foldAll n w γ)) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Fin.snoc_last]
    exact congrArg (fun c : Fin n → Ch ↦ honestRoundPoly m sl slₐ st (ε : R)
      (fun k ↦ (c k : R)) (foldAll n w c)) (before_last γ g)
  · rw [Fin.snoc_castSucc]
    exact congrArg (fun c : Fin i → Ch ↦ honestRoundPoly m sl slₐ st (ε : R)
      (fun k ↦ (c k : R)) (foldAll i w c)) (before_castSucc γ g i)

/-- `claimAfter` is `finalClaim`. -/
theorem finalClaim_eq : ∀ (n : ℕ) (μ : M) (h : Fin n → UniPoly M dₛ) (γ : Fin n → Ch),
    finalClaim n μ (fun i ↦ (γ i : R)) h = claimAfter μ h γ
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | n + 2, μ, h, γ => by
      change finalClaim (n + 1) ((h 0).eval (γ 0 : R)) (fun i ↦ (Fin.tail γ i : R)) (Fin.tail h) = _
      rw [finalClaim_eq (n + 1)]
      rfl

variable [SampleableType Ch] [DecidableEq M]

/-- The outcome of the first `n` rounds as a function of the challenges `γ`: the transcripts of the
rounds and what round `n` starts from, with the running verdict `b`. -/
def afterRounds (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (μ : M) (st : St) (ε : Ch) (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (w : FoldedWitness R ℓ a dₘ dₛ r) {n : ℕ} (γ : Fin n → Ch) (b : Bool) :
    ((i : Fin n) → Generic.Transcript oracleRoles (roundProtocolSpec M Ch dₛ)) ×
      LoopState (fun j ↦ RoundStatement M St Ch j)
        (fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle) (fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) n :=
  (fun i ↦ ⟨roundPoly m sl slₐ st ε w γ i, γ i, ⟨⟩⟩,
    (((((claimAfter μ (roundPoly m sl slₐ st ε w γ) γ, st, ε), γ), y), foldAll n w γ), b))

omit [SampleableType Ch] [DecidableEq M] in
/-- The outcome of one more round. -/
theorem afterRounds_snoc (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (μ : M) (st : St) (ε : Ch) (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (w : FoldedWitness R ℓ a dₘ dₛ r) {n : ℕ} (γ : Fin n → Ch) (g : Ch) (b b' : Bool) :
    afterRounds m sl slₐ μ st ε y w (Fin.snoc γ g : Fin (n + 1) → Ch) b =
      (Fin.snoc (α := fun _ ↦ Generic.Transcript oracleRoles (roundProtocolSpec M Ch dₛ))
        (afterRounds m sl slₐ μ st ε y w γ b').1
        ⟨honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) (foldAll n w γ), g, ⟨⟩⟩,
      (((((((honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) (foldAll n w γ)).eval (g : R),
        st, ε), (Fin.snoc γ g : Fin (n + 1) → Ch)), y), foldWitness (g : R) (foldAll n w γ)),
          b))) := by
  refine Prod.ext ?_ ?_
  · funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [afterRounds, roundPoly_snoc, Fin.snoc_last]
    · simp only [afterRounds, roundPoly_snoc, Fin.snoc_castSucc]
  · simp only [afterRounds, claimAfter, roundPoly_snoc, Fin.snoc_last, foldAll_snoc]

/-- **The sumcheck loop under uniform challenges.** In the joint run of the first `n` rounds the
challenges are a uniform tuple `γ`, and the transcripts, the claim and the prover's state are
`afterRounds` of `γ`. The running verdict `flag γ` is left unspecified. -/
theorem runRounds_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (μ : M) (st : St) (ε : Ch)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) (w : FoldedWitness R ℓ a dₘ dₛ r)
    (ok : Bool) : ∀ n : ℕ, ∃ flag : (Fin n → Ch) → Bool,
    runRounds (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
      (p := fun _ ↦ roundProtocolSpec M Ch dₛ) n
      (fun _ ↦ uniformDraw (roundProtocolSpec M Ch dₛ))
      (fun j x ↦ sumcheckRound m sl slₐ j x)
      ((((((μ, st, ε), (Fin.elim0 : Fin 0 → Ch)), y), w), ok)) =ᵈ
    (do let γ ← $ᵗ (Fin n → Ch); pure (afterRounds m sl slₐ μ st ε y w γ (flag γ)))
  | 0 => by
      refine ⟨fun _ ↦ ok, ?_⟩
      have h : (fun γ : Fin 0 → Ch ↦ (pure (afterRounds m sl slₐ μ st ε y w γ ok) : ProbComp _)) =
          fun _ ↦ pure (afterRounds m sl slₐ μ st ε y w (Fin.elim0 : Fin 0 → Ch) ok) :=
        funext fun γ ↦ by rw [Subsingleton.elim γ Fin.elim0]
      change _ =ᵈ (($ᵗ (Fin 0 → Ch) : ProbComp _) >>= fun γ ↦
        (pure (afterRounds m sl slₐ μ st ε y w γ ok) : ProbComp _))
      rw [h]
      refine _root_.EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const _ _).symm
      have h' : (pure (fun i ↦ i.elim0,
          ((((((μ, st, ε), (Fin.elim0 : Fin 0 → Ch)), y), w), ok))) : ProbComp _) =
          pure (afterRounds m sl slₐ μ st ε y w (Fin.elim0 : Fin 0 → Ch) ok) :=
        congrArg pure (Prod.ext (funext fun i ↦ i.elim0) rfl)
      rw [← h']
      exact _root_.EvalDistEq.refl _
  | n + 1 => by
      obtain ⟨flag, ih⟩ := runRounds_sumcheckRound m sl slₐ μ st ε y w ok n
      refine ⟨fun γ ↦ flag (Fin.init γ) &&
        decide ((roundPoly m sl slₐ st ε w γ (Fin.last n)).eval (0 : R) +
          (roundPoly m sl slₐ st ε w γ (Fin.last n)).eval (1 : R) =
            claimAfter μ (roundPoly m sl slₐ st ε w (Fin.init γ)) (Fin.init γ)), ?_⟩
      refine (_root_.EvalDistEq.bind_left ih _).trans ?_
      refine _root_.EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_left (uniformSample_snoc n) _).symm
      simp only [bind_assoc, pure_bind]
      refine _root_.EvalDistEq.bind_right _ fun γ ↦ ?_
      have h₁ := withDraw_sumcheckRound (ι := ι) («Σ» := «Σ») m sl slₐ n
        (claimAfter μ (roundPoly m sl slₐ st ε w γ) γ) st ε γ y (foldAll n w γ) (flag γ)
      refine _root_.EvalDistEq.trans (_root_.EvalDistEq.bind_left
        ((congrArg (_ =ᵈ ·) h₁).mp (_root_.EvalDistEq.refl _)) _) ?_
      simp only [bind_assoc, pure_bind]
      refine _root_.EvalDistEq.bind_right _ fun g ↦ ?_
      rw [afterRounds_snoc m sl slₐ μ st ε y w γ g _ (flag γ), Fin.init_snoc, roundPoly_snoc,
        Fin.snoc_last]
      have h_some {α : Type} (b : Bool) (x : α) :
          (if b = true then some x else none).isSome = b := by cases b <;> rfl
      simp only [h_some]
      exact _root_.EvalDistEq.refl _
end Loop

end Zook

end Whir
