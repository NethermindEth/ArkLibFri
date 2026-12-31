/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Stage
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Honest
public import ArkLib.Interactive.Security.UniformQueryZK.Script

/-! # ZOOK: the honest run of the sumcheck scripts

The honest runs of the scripts `maskRound` and `sumcheckRound`, and the honest run of the first
`n` sumcheck rounds in closed form: uniform challenges `γ`, the honest round polynomials
`honestRounds`, the claim `finalClaim` and the folded state `foldAll`.

The loop of a script runs the rounds from the first to the last, so its closed form adds a round
at the end. `honestRounds`, `foldAll` and `finalClaim` recurse on the first round. The lemmas
`honestRounds_snoc`, `foldAll_snoc` and `finalClaim_snoc` relate the two.

## Main statements

* `scriptRun_maskRound`, `scriptRun_sumcheckRound`: the honest runs of the two scripts.
* `honestRounds_snoc`, `foldAll_snoc`, `finalClaim_snoc`: one more round at the end.
* `roundsRun_sumcheckRound`: the honest run of the first `n` sumcheck rounds.
* `roundsClaim_sumcheckRound`: the claim after the first `n` rounds on the honest transcripts.

## Correspondence with [CFW26]

* `roundsRun_sumcheckRound`: the honest prover of Construction 6.4.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

variable {R M ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {«Σ» : Type} {k ℓ a dₘ dₛ r : ℕ} {Ch : Set R} [SampleableType Ch]

omit [DecidableEq M] in
/-- The honest run of the mask round: the mask sum, then the combination randomness. -/
theorem scriptRun_maskRound (m : Fin dₘ → M) (x : M × St)
    (y : InterleavedWord ι «Σ» (k + 0)) (w : MaskedWitness R k ℓ a dₘ dₛ r) :
    scriptRun (maskRound (ι := ι) («Σ» := «Σ») (Ch := Ch) m) x y w = (do
      let ε ← $ᵗ Ch
      pure ((⟨(∑ b : BHypercube k, U (witnessMask w) m (b : Fin k → R) : M), ⟨ε, PUnit.unit⟩⟩ :
        OracleTranscript (maskProtocolSpec M Ch)), initWitness w)) := by
  simp only [scriptRun, coreRun, maskRound, withInputOracles, drawnRunAux_send_oracle,
    drawnRunAux_challenge_oracle, drawnRunAux_finish, drawnRunAux_proverUpdate, maskProtocolSpec,
    childDraw_uniformDraw_message, childDraw_uniformDraw_challenge, pure_bind, bind_assoc,
    map_bind, map_pure]
  rfl

/-- The honest run of a sumcheck round: the honest round polynomial, then the challenge. -/
theorem scriptRun_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) (j : ℕ) (x : RoundStatement M St Ch j)
    (y : InterleavedWord ι «Σ» (k + 0)) (w : FoldedWitness R ℓ a dₘ dₛ r) :
    scriptRun (sumcheckRound (ι := ι) («Σ» := «Σ») m sl slₐ j) x y w = (do
      let g ← $ᵗ Ch
      pure ((⟨honestRoundPoly m sl slₐ x.1.2.1 (x.1.2.2 : R) (fun i ↦ (x.2 i : R)) w,
        ⟨g, PUnit.unit⟩⟩ : OracleTranscript (roundProtocolSpec M Ch dₛ)),
        foldWitness (g : R) w)) := by
  simp only [scriptRun, coreRun, sumcheckRound, withInputOracles, drawnRunAux_send_oracle,
    drawnRunAux_challenge_oracle, drawnRunAux_finish, drawnRunAux_proverUpdate,
    drawnRunAux_check, roundProtocolSpec, childDraw_uniformDraw_message,
    childDraw_uniformDraw_challenge, pure_bind, bind_assoc, map_bind, map_pure]
  rfl

section Snoc

variable {α : Type} {n : ℕ}

/-- A function extended at the end, read from its first value. -/
theorem snoc_eq_cons (γ : Fin (n + 1) → α) (g : α) :
    (Fin.snoc γ g : Fin (n + 2) → α) = Fin.cons (γ 0) (Fin.snoc (Fin.tail γ) g) := by
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]

/-- The function on `Fin 1` with the value `g`, as a `snoc` and as a `cons`. -/
theorem snoc_elim0_eq_cons (g : α) :
    (Fin.snoc (Fin.elim0 : Fin 0 → α) g : Fin 1 → α) = Fin.cons g Fin.elim0 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ j.elim0) i
  rfl

/-- A uniform function on `Fin (n + 1)` is a uniform function on `Fin n` with a uniform last
value. -/
theorem uniformSample_snoc_evalDistEq [SampleableType α] :
    (do
      let γ ← $ᵗ (Fin n → α)
      let g ← $ᵗ α
      pure (Fin.snoc γ g : Fin (n + 1) → α)) =ᵈ ($ᵗ (Fin (n + 1) → α)) := by
  have h : (do
      let γ ← $ᵗ (Fin n → α)
      let g ← $ᵗ α
      pure (Fin.snoc γ g : Fin (n + 1) → α)) =
      (fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) <$>
        ($ᵗ ((Fin n → α) × α)) := by
    simp [SampleableType.uniformSample_prod_eq_bind]
  rw [h]
  refine SampleableType.map_uniformSample_evalDistEq_of_bijective
    ⟨fun a b hab ↦ ?_, fun v ↦ ⟨(Fin.init v, v (Fin.last n)), Fin.snoc_init_self v⟩⟩
  have h₁ := congrArg Fin.init hab
  have h₂ := congrFun hab (Fin.last n)
  simp only [Fin.init_snoc, Fin.snoc_last] at h₁ h₂
  exact Prod.ext h₁ h₂

/-- Sampling from a type with one element returns that element. -/
theorem uniformSample_subsingleton_evalDistEq {β : Type} [SampleableType β] [Subsingleton β]
    (b : β) : ($ᵗ β : ProbComp β) =ᵈ (pure b : ProbComp β) := by
  let inst : SampleableType Unit := instSampleableTypeOfUnique Unit
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective (α := Unit) (β := β)
    (f := fun _ ↦ b) ⟨fun _ _ _ ↦ rfl, fun c ↦ ⟨(), Subsingleton.elim _ _⟩⟩
  exact h.symm.trans (by rfl)

end Snoc

section Closed

variable {D : ℕ}

omit [DecidableEq M] [SampleableType Ch] in
/-- The prover's state after one more challenge. -/
theorem foldAll_snoc : ∀ (n : ℕ) (w : FoldedWitness R ℓ a dₘ dₛ r) (γ : Fin n → Ch) (g : Ch),
    foldAll (n + 1) w (Fin.snoc γ g) = foldWitness (g : R) (foldAll n w γ)
  | 0, w, γ, g => by
      rw [Subsingleton.elim γ Fin.elim0, snoc_elim0_eq_cons]
      rfl
  | n + 1, w, γ, g => by
      rw [snoc_eq_cons, foldAll, Fin.cons_zero, Fin.tail_cons, foldAll_snoc n, foldAll]

omit [DecidableEq M] [SampleableType Ch] in
/-- The claim after one more round is the value of the last round polynomial at its challenge. -/
theorem finalClaim_snoc : ∀ (n : ℕ) (μ : M) (γ : Fin n → R) (g : R) (h : Fin n → UniPoly M D)
    (h' : UniPoly M D),
    finalClaim (n + 1) μ (Fin.snoc γ g) (Fin.snoc h h') = UniPoly.eval h' g
  | 0, μ, γ, g, h, h' => by
      rw [Subsingleton.elim γ Fin.elim0, Subsingleton.elim h Fin.elim0, snoc_elim0_eq_cons,
        snoc_elim0_eq_cons]
      rfl
  | n + 1, μ, γ, g, h, h' => by
      rw [snoc_eq_cons γ, snoc_eq_cons h, finalClaim, Fin.tail_cons, Fin.tail_cons,
        finalClaim_snoc n]

omit [DecidableEq M] [SampleableType Ch] in
/-- The honest round polynomials of `n + 1` rounds are those of the first `n` rounds, then the
round polynomial of the state after them. -/
theorem honestRounds_snoc (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (st : St) (ε : Ch) : ∀ (n j K' : ℕ) (h : K' = j + n) (γ' : Fin j → Ch)
      (w : FoldedWitness R ℓ a dₘ dₛ r) (γ : Fin n → Ch) (g : Ch),
    honestRounds m sl slₐ st ε (n + 1) γ' w (Fin.snoc γ g) =
      Fin.snoc (honestRounds m sl slₐ st ε n γ' w γ)
        (honestRoundPoly m sl slₐ st (ε : R)
          (fun i : Fin K' ↦ ((Fin.append γ' γ (Fin.cast h i) : Ch) : R)) (foldAll n w γ))
  | 0, j, _, rfl, γ', w, γ, g => by
      have h_pre : (fun i : Fin (j + 0) ↦ ((Fin.append γ' γ (Fin.cast rfl i) : Ch) : R)) =
          fun i ↦ (γ' i : R) :=
        funext fun i ↦ congrArg Subtype.val (Fin.append_left γ' γ i)
      rw [h_pre, Subsingleton.elim γ Fin.elim0, snoc_elim0_eq_cons]
      simp only [honestRounds, foldAll]
      exact (snoc_elim0_eq_cons _).symm
  | n + 1, j, K', h, γ', w, γ, g => by
      have h' : K' = j + 1 + n := by omega
      have ih := honestRounds_snoc m sl slₐ st ε n (j + 1) K' h' (Fin.snoc γ' (γ 0))
        (foldWitness (γ 0 : R) w) (Fin.tail γ) g
      rw [snoc_eq_cons γ g, honestRounds, Fin.cons_zero, Fin.tail_cons, ih,
        Fin.cons_snoc_eq_snoc_cons]
      have h_pre := append_snoc_tail γ' γ h h'
      rw [show (fun i : Fin K' ↦ ((Fin.append (Fin.snoc γ' (γ 0) : Fin (j + 1) → Ch) (Fin.tail γ)
          (Fin.cast h' i) : Ch) : R)) =
        fun i ↦ ((Fin.append γ' γ (Fin.cast h i) : Ch) : R) from
          funext fun i ↦ congrArg Subtype.val (congrFun h_pre i)]
      rfl

end Closed

section Rounds

omit [SampleableType Ch] in
/-- The claim after a sumcheck round: the value of the round polynomial at the challenge. -/
theorem evalClaim_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) (j : ℕ) (x : RoundStatement M St Ch j)
    (y : InterleavedWord ι «Σ» (k + 0)) (h : UniPoly M dₛ) (g : Ch) :
    (sumcheckRound (ι := ι) («Σ» := «Σ») (R := R) (ℓ := ℓ) (a := a) (dₘ := dₘ) (r := r) m sl slₐ j
      x).evalClaim y ⟨h, ⟨g, PUnit.unit⟩⟩ =
      (((h.eval (g : R), x.1.2.1, x.1.2.2), Fin.snoc x.2 g), y) := by
  rfl


/-- The transcripts of the first `n` sumcheck rounds for the challenges `γ`, with the honest round
polynomials. -/
def roundTranscripts (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St)) (slₐ : ⟨M{2 ^ k * a}|(St))
    (st : St) (ε : Ch) (w : FoldedWitness R ℓ a dₘ dₛ r) (n : ℕ) (γ : Fin n → Ch) :
    (i : Fin n) → OracleTranscript (roundProtocolSpec M Ch dₛ) :=
  fun i ↦ ⟨honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ i, ⟨γ i, PUnit.unit⟩⟩

omit [DecidableEq M] [SampleableType Ch] in
/-- The honest round polynomials of `n + 1` rounds from the start. -/
theorem honestRounds_snoc_zero (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) (st : St) (ε : Ch) (w : FoldedWitness R ℓ a dₘ dₛ r) (n : ℕ)
    (γ : Fin n → Ch) (g : Ch) :
    honestRounds m sl slₐ st ε (n + 1) (Fin.elim0 : Fin 0 → Ch) w (Fin.snoc γ g) =
      Fin.snoc (honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ)
        (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) (foldAll n w γ)) := by
  rw [honestRounds_snoc m sl slₐ st ε n 0 n (Nat.zero_add n).symm]
  have h_pre := append_elim0_cast γ
  rw [show (fun i : Fin n ↦ ((Fin.append (Fin.elim0 : Fin 0 → Ch) γ
      (Fin.cast (Nat.zero_add n).symm i) : Ch) : R)) = fun i ↦ (γ i : R) from
    funext fun i ↦ congrArg Subtype.val (congrFun h_pre i)]

omit [SampleableType Ch] in
/-- The claim after the first `n` sumcheck rounds, on the transcripts of the honest prover. -/
theorem roundsClaim_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) (μ : M) (st : St) (ε : Ch)
    (y : InterleavedWord ι «Σ» (k + 0)) (w : FoldedWitness R ℓ a dₘ dₛ r) :
    ∀ (n : ℕ) (γ : Fin n → Ch),
    roundsClaim (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
        (B := fun _ ↦ (interleavedSlot ι «Σ» (k + 0)).bundle)
        (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) n
        (fun j x ↦ sumcheckRound m sl slₐ j x) ((μ, st, ε), Fin.elim0) y
        (roundTranscripts m sl slₐ st ε w n γ) =
      (((finalClaim n μ (fun i ↦ (γ i : R))
        (honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ), st, ε), γ), y)
  | 0, γ => by
      rw [Subsingleton.elim γ Fin.elim0]
      rfl
  | n + 1, γ => by
      rw [← Fin.snoc_init_self γ]
      have h_tr : (fun i : Fin n ↦ roundTranscripts m sl slₐ st ε w (n + 1)
          (Fin.snoc (Fin.init γ) (γ (Fin.last n))) i.castSucc) =
          roundTranscripts m sl slₐ st ε w n (Fin.init γ) := by
        funext i
        simp only [roundTranscripts, honestRounds_snoc_zero, Fin.snoc_castSucc]
      have ih := roundsClaim_sumcheckRound m sl slₐ μ st ε y w n (Fin.init γ)
      simp only [roundsClaim]
      rw [h_tr]
      refine (congrArg (fun cl : RoundStatement M St Ch n × InterleavedWord ι «Σ» (k + 0) ↦
        (sumcheckRound (ι := ι) («Σ» := «Σ») (R := R) (ℓ := ℓ) (a := a) (dₘ := dₘ) (r := r) m sl
          slₐ n cl.1).evalClaim cl.2 (roundTranscripts m sl slₐ st ε w (n + 1)
            (Fin.snoc (Fin.init γ) (γ (Fin.last n))) (Fin.last n))) ih).trans ?_
      simp only [roundTranscripts, honestRounds_snoc_zero, Fin.snoc_last, coe_snoc_challenge,
        finalClaim_snoc]
      rfl

/-- **The honest run of the first `n` sumcheck rounds**: uniform challenges, the honest round
polynomials, the claim after the rounds and the folded state. -/
theorem roundsRun_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ k * ℓ}|(St))
    (slₐ : ⟨M{2 ^ k * a}|(St)) (μ : M) (st : St) (ε : Ch)
    (y : InterleavedWord ι «Σ» (k + 0)) (w : FoldedWitness R ℓ a dₘ dₛ r) : ∀ n : ℕ,
    roundsRun (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
        (B := fun _ ↦ (interleavedSlot ι «Σ» (k + 0)).bundle)
        (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) n
        (fun j x ↦ sumcheckRound m sl slₐ j x)
        (fun _ ↦ uniformDraw (roundProtocolSpec M Ch dₛ)) ((μ, st, ε), Fin.elim0) y w =ᵈ
      (fun γ : Fin n → Ch ↦ (roundTranscripts m sl slₐ st ε w n γ,
        ((finalClaim n μ (fun i ↦ (γ i : R))
          (honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ), st, ε), γ), y,
        foldAll n w γ)) <$> ($ᵗ (Fin n → Ch))
  | 0 => by
      refine EvalDistEq.symm (((uniformSample_subsingleton_evalDistEq
        (Fin.elim0 : Fin 0 → Ch)).map _).trans ?_)
      simp only [map_pure, roundsRun]
      refine Eq.subst (motive := fun z ↦ _ =ᵈ z) ?_ EvalDistEq.rfl
      congr 2
      funext i
      exact i.elim0
  | n + 1 => by
      have ih := roundsRun_sumcheckRound m sl slₐ μ st ε y w n
      have h_poly (γ : Fin n → Ch) (g : Ch) :
          honestRounds m sl slₐ st ε (n + 1) (Fin.elim0 : Fin 0 → Ch) w (Fin.snoc γ g) =
            Fin.snoc (honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ)
              (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) (foldAll n w γ)) := by
        rw [honestRounds_snoc m sl slₐ st ε n 0 n (Nat.zero_add n).symm]
        have h_pre := append_elim0_cast γ
        rw [show (fun i : Fin n ↦ ((Fin.append (Fin.elim0 : Fin 0 → Ch) γ
            (Fin.cast (Nat.zero_add n).symm i) : Ch) : R)) = fun i ↦ (γ i : R) from
          funext fun i ↦ congrArg Subtype.val (congrFun h_pre i)]
      refine EvalDistEq.trans ?_ ((uniformSample_snoc_evalDistEq (α := Ch) (n := n)).map _)
      simp only [roundsRun, map_bind, map_pure]
      refine (ih.bind_left _).trans ?_
      rw [bind_map_left]
      refine EvalDistEq.bind_right _ fun γ ↦ ?_
      have h_run := scriptRun_sumcheckRound (ι := ι) («Σ» := «Σ») (r := r) m sl slₐ n
        ((finalClaim n μ (fun i ↦ (γ i : R))
          (honestRounds m sl slₐ st ε n (Fin.elim0 : Fin 0 → Ch) w γ), st, ε), γ) y
        (foldAll n w γ)
      unfold scriptRun at h_run
      simp only [Fin.val_last]
      rw [h_run, bind_assoc]
      refine EvalDistEq.bind_right _ fun g ↦ ?_
      rw [pure_bind]
      refine Eq.subst (motive := fun z ↦ _ =ᵈ z) ?_ EvalDistEq.rfl
      congr 1
      simp only [foldAll_snoc, h_poly, coe_snoc_challenge, finalClaim_snoc]
      refine Prod.ext ?_ rfl
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simp only [roundTranscripts, h_poly, Fin.snoc_last]
      · simp only [roundTranscripts, h_poly, Fin.snoc_castSucc]

end Rounds

end Zook
