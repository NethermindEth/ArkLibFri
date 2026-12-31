/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptSumcheck
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.SumcheckClaim

/-! # ZOOK: zero knowledge of the sumcheck script

Lemma 6.5 of [CFW26] for the honest run of a script. The script `sumcheckSwitch` is the
zero-knowledge sumcheck followed by `toSwitch`, which reads its output as a claim on a word of
`C^{+p}`. It is the script `stage` without the code switch.

## Main definitions

* `sumcheckSwitch`: the sumcheck with its output read as a claim on a word of `C^{+p}`.
* `sumcheckObservation`: what the verifier sees of it.

## Main statements

* `scriptRun_foldOutput`, `scriptRun_toSwitch`: the glue scripts make no move.
* `evalClaim_sumcheckSwitch`: the claim of the script on a transcript.
* `roundsClaim_sumcheckRound_snd`: the sumcheck rounds do not change the word.
* `sumcheckSwitch_run_evalDistEq`: the observed honest run of the script.
* `sumcheckSwitch_hvzk`: the script is honest-verifier zero-knowledge on true claims and fresh
  input words.

## Correspondence with [CFW26]

* `sumcheckSwitch_run_evalDistEq`: the honest prover of Construction 6.4.
* `sumcheckSwitch_hvzk`: Lemma 6.5.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation RightActions

variable {R M ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {K ℓ a dₘ dₛ r w : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- The honest run of `foldOutput`: no move. -/
theorem scriptRun_foldOutput (m : Fin dₘ → M) (x : RoundStatement M St Ch K)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (wit : FoldedWitness R ℓ a dₘ dₛ r) :
    scriptRun (foldOutput (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ)
      (a := a) (dₛ := dₛ) (r := r) m) x y wit = pure (PUnit.unit, wit) := by
  simp only [scriptRun, coreRun, foldOutput, withInputOracles, drawnRunAux_finish,
    drawnRunAux_proverUpdate, pure_bind, map_pure]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] in
/-- The honest run of `toSwitch`: no move. -/
theorem scriptRun_toSwitch (x : OutputStatement M St R Ch K dₘ)
    (y : InterleavedWord ι (Fin w → M) 0) (wit : FoldedWitness R ℓ a dₘ dₛ r) :
    scriptRun (toSwitch (ι := ι) (w := w) (M := M) (St := St) (R := R) (Ch := Ch) (K := K)
      (dₘ := dₘ) (ℓ := ℓ) (a := a) (dₛ := dₛ) (r := r)) x y wit =
      pure (PUnit.unit, plusWitness wit) := by
  simp only [scriptRun, coreRun, toSwitch, withInputOracles, drawnRunAux_finish,
    drawnRunAux_proverUpdate, pure_bind, map_pure]

/-- The zero-knowledge sumcheck with its output read as a claim on a word of `C^{+p}`: the script
`sumcheck`, then `toSwitch`. It is the script `stage` without the code switch. -/
def sumcheckSwitch (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) :
    OracleScript
      (M × St) (interleavedSlot ι (Fin w → M) (K + 0)).bundle
      (M × SumcheckState M St R Ch K dₘ) (OracleSlot.word ι (Fin w → M)).bundle
      (sumcheckProtocolSpec M Ch K dₛ)
      (MaskedWitness R K ℓ a dₘ dₛ r) ((Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R)) :=
  protocol
    input statement
    run maskRound m
    repeat j < K, statement (RoundStatement M St Ch j)
      run sumcheckRound m sl slₐ j
    run foldOutput m
    run toSwitch

variable {d : ℕ}

/-- What the verifier sees of the sumcheck: the mask sum, the combination randomness, the
challenges and the round polynomials. It makes no query. A symbol of the output word is computed
from the column of the input word at the same position. -/
def sumcheckObservation :
    Observation (M × St) ι (BHypercube (K + 0) → Fin w → M) (sumcheckProtocolSpec M Ch K (d + 2))
      (SumcheckView M Ch K d) 0 ι (BHypercube K → Fin w → M) :=
  fun _ y tr ↦
    let s := Generic.Transcript.split (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        OracleProtocolSpec.done) tr
    let rs := repeatSplit (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K s.2
    ((s.1.1, s.1.2.1, fun i ↦ (rs.1 i).2.1, fun i ↦ (rs.1 i).1), Fin.elim0, y)

/-- The script `sumcheckSwitch` as a composition and a loop. -/
theorem sumcheckSwitch_eq (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (x : M × St) :
    sumcheckSwitch (ι := ι) (w := w) (Ch := Ch) (r := r) (dₛ := dₛ) m sl slₐ x =
      (maskRound m x).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
          (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ toSwitch y)) :=
  rfl

/-- The claim of the sumcheck on a transcript, from the claim after the rounds: the output
statement, and the fold of the word as a word with one row. -/
theorem evalClaim_sumcheckSwitch (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (μ : M) (st : St)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (μt : M) (ε : Ch)
    (trs : Fin K → OracleTranscript (roundProtocolSpec M Ch dₛ)) :
    (sumcheckSwitch (r := r) (ℓ := ℓ) (a := a) m sl slₐ (μ, st)).evalClaim y
      (Generic.Transcript.append (maskProtocolSpec M Ch)
        (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K
          OracleProtocolSpec.done)
        ⟨μt, ⟨ε, PUnit.unit⟩⟩
        (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) K trs PUnit.unit)) =
      (fun cl : RoundStatement M St Ch K × InterleavedWord ι (Fin w → M) (K + 0) ↦
        (((cl.1.1.1, ((cl.1.1.2.1, cl.1.2), cl.1.1.2.2), ((fun i ↦ (cl.1.2 i : R)), m)) :
          M × SumcheckState M St R Ch K dₘ),
          fun z ↦ fold K cl.2 (fun i ↦ (cl.1.2 i : R)) z Fin.elim0))
      (roundsClaim (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
        (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
        (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) K
        (fun j x ↦ sumcheckRound m sl slₐ j x) ((μt + μ <• (ε : R), st, ε), Fin.elim0) y trs) := by
  rw [sumcheckSwitch_eq]
  refine (evalClaim_bind _ _ _ _ _).trans ?_
  refine (evalClaim_repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
    (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
    (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
    (p := fun _ ↦ roundProtocolSpec M Ch dₛ) K _ _ _ _ _ _).trans ?_
  refine (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done) _ _ _ PUnit.unit _).trans ?_
  rfl


omit [DecidableEq M] in
/-- The claim after the mask round. -/
theorem evalClaim_maskRound (m : Fin dₘ → M) (μ : M) (st : St)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (μt : M) (ε : Ch) :
    (maskRound (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
      (dₛ := dₛ) (r := r) m (μ, st)).evalClaim y ⟨μt, ⟨ε, PUnit.unit⟩⟩ =
      (((μt + μ <• (ε : R), st, ε), Fin.elim0), y) :=
  rfl

omit [DecidableEq M] in
/-- The claim of `foldOutput`. -/
theorem evalClaim_foldOutput (m : Fin dₘ → M) (x : RoundStatement M St Ch K)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (u : PUnit) :
    (foldOutput (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
      (dₛ := dₛ) (r := r) m x).evalClaim y u =
      ((x.1.1, ((x.1.2.1, x.2), x.1.2.2), ((fun i ↦ (x.2 i : R)), m)),
        fold K y fun i ↦ (x.2 i : R)) :=
  rfl

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] in
/-- The claim of `toSwitch`. -/
theorem evalClaim_toSwitch (x : OutputStatement M St R Ch K dₘ)
    (y : InterleavedWord ι (Fin w → M) 0) (u : PUnit) :
    (toSwitch (ι := ι) (w := w) (M := M) (St := St) (R := R) (Ch := Ch) (K := K)
      (dₘ := dₘ) (ℓ := ℓ) (a := a) (dₛ := dₛ) (r := r) x).evalClaim y u =
      (x, fun z ↦ y z Fin.elim0) :=
  rfl

/-- The sumcheck rounds do not change the word. -/
theorem roundsClaim_sumcheckRound_snd (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (x : RoundStatement M St Ch 0)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) :
    ∀ (n : ℕ) (trs : Fin n → OracleTranscript (roundProtocolSpec M Ch dₛ)),
    (roundsClaim (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
        (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
        (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) n
        (fun j x ↦ sumcheckRound m sl slₐ j x) x y trs).2 = y
  | 0, _ => rfl
  | n + 1, trs => roundsClaim_sumcheckRound_snd m sl slₐ x y n fun i ↦ trs i.castSucc

variable [SampleableType Ch]

/-- **The honest run of the sumcheck script**, as it is observed: uniform challenges, and the view
`maskView` of the transcript of the mask polynomial plus `sumcheckClaim`. The output statement and
the output witness are `sumcheckStmt` and `sumcheckWit` of the view, and the data under the output
word is the input word. -/
theorem sumcheckSwitch_run_evalDistEq (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (x : M × St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ (d + 2) r) :
    (scriptExecution (sumcheckSwitch (Ch := Ch) m sl slₐ) sumcheckObservation sumcheckAns).run
      x y wit =ᵈ (do
        let ε ← $ᵗ Ch
        let γ ← $ᵗ (Fin K → Ch)
        pure ⟨maskView m (maskSeed R K dₘ (d + 2) r wit.2).1 ε γ
            (sumcheckClaim m sl slₐ x wit.1 ε γ), Fin.elim0,
          sumcheckStmt m x (maskView m (maskSeed R K dₘ (d + 2) r wit.2).1 ε γ
            (sumcheckClaim m sl slₐ x wit.1 ε γ)),
          sumcheckWit (wit.1, maskSeed R K dₘ (d + 2) r wit.2)
            (maskView m (maskSeed R K dₘ (d + 2) r wit.2).1 ε γ
              (sumcheckClaim m sl slₐ x wit.1 ε γ)), y⟩) := by
  obtain ⟨μ, st⟩ := x
  simp only [scriptExecution]
  have h_s : scriptRun (sumcheckSwitch (Ch := Ch) m sl slₐ) (μ, st) y wit =
      scriptRun (p := sumcheckProtocolSpec M Ch K (d + 2))
        (fun x ↦ (maskRound m x).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
          (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ toSwitch y))) (μ, st) y wit :=
    rfl
  rw [h_s, scriptRun_bind, scriptRun_maskRound]
  simp only [scriptRun_repeatUp, scriptRun_done_bind, scriptRun_foldOutput, scriptRun_toSwitch,
    bind_assoc, pure_bind, map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun ε ↦ ?_
  have h_r := roundsRun_sumcheckRound (ι := ι) («Σ» := Fin w → M) m sl slₐ
    ((∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) + μ <• (ε : R)) st ε y
    (initWitness wit) K
  refine (h_r.bind_left _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun γ ↦ ?_
  refine Eq.subst (motive := fun z ↦ _ =ᵈ z) ?_ EvalDistEq.rfl
  congr 1
  rw [evalClaim_sumcheckSwitch, roundsClaim_sumcheckRound]
  simp only [sumcheckObservation, Generic.Transcript.split_append, repeatSplit_repeatJoin,
    roundTranscripts]
  have h_view : maskView m ((maskSeed R K dₘ (d + 2) r) wit.2).1 ε γ
      (sumcheckClaim m sl slₐ (μ, st) wit.1 ε γ) =
      (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R), ε, γ,
        honestRounds m sl slₐ st ε K (Fin.elim0 : Fin 0 → Ch) (initWitness wit) γ) := by
    unfold maskView
    rw [maskRounds_add_sumcheckClaim m sl slₐ (μ, st) wit.1 _ (witnessSeed wit) ε γ, ← sum_U]
    rfl
  rw [h_view]
  rfl


variable [SampleableType R] [SampleableType ι] [SampleableType (Rows R K r)]

/-- **Zero knowledge of the sumcheck script.** Let `m` generate `M`, let the challenges be
central, and let `Enc_C` be zero-knowledge with `p` spare coordinates and error `ζ`. On a true claim
and a fresh input word, and for every distinguisher that makes `t` uniform queries to the output
word, the simulated view of `sumcheckSimulator` is at distance at most `2^K ζ` from the observed
honest run of the script `sumcheckSwitch`. The simulator makes `t` uniform queries to the input
word. -/
theorem sumcheckSwitch_hvzk {t : ℕ} (m : Fin dₘ → M)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    {simC : (Fin t → ι) → ProbComp (Fin t → Fin w → M)} {ζ : ℝ}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (h_zk : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t simC ζ)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) {S O : Type}
    (D : UniformQuery (M × SumcheckState M St R Ch K dₘ) ι (Fin w → M) t S O)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    HVZKOn (scriptExecution (sumcheckSwitch (Ch := Ch) m sl slₐ) sumcheckObservation sumcheckAns)
      D
      (sumcheckSimulator m
        (fun (x : M × St) ε γ ↦ baseRounds K (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns D) Fin.elim0 x
      (freshInput (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) f) (2 ^ K * ζ) := by
  have h_central : ∀ (c : Ch) (y : R), (c : R) * y = y * c := fun c y ↦ (h_Ch c y).eq
  have h_bij := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (maskSeed R K dₘ (d + 2) r).bijective
  unfold HVZKOn
  refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq ?_ ?_)
    (sumcheckView_tvDist_le Enc_C m h_m h_Ch h_zk (sumcheckClaim m sl slₐ)
      (fun (x : M × St) ε γ ↦ baseRounds K (x.1 <• (ε : R)) fun j ↦ (γ j : R))
      (sumcheckStmt m) sumcheckAns D x f
      fun ε γ ↦ ⟨x.1 <• (ε : R), sumcheckClaim_consistent h_central h_d sl slₐ m x f h_x ε γ,
        consistent_baseRounds _ _ _⟩)
  · simp only [freshInput, Execution.extView, bind_assoc, pure_bind]
    refine EvalDistEq.trans ?_ (h_bij.bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun rnd ↦ ?_
    refine ((sumcheckSwitch_run_evalDistEq m sl slₐ x _ (f, rnd)).bind_left _).trans ?_
    have h_none : (fun i : Fin 0 ↦ Function.uncurry (Enc_C_flat' (k := K) Enc_C) (f, rnd)
        (Fin.elim0 i)) = Fin.elim0 :=
      Subsingleton.elim _ _
    simp only [bind_assoc, pure_bind, h_none]
    exact EvalDistEq.rfl
  · simp only [freshInput, bind_assoc, pure_bind]
    refine EvalDistEq.trans ?_ (h_bij.bind_left _)
    rw [bind_map_left]
    exact EvalDistEq.rfl

end Zook
