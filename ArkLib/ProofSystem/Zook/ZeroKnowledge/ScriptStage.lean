/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Protocol
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptCodeSwitch
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptSumcheck

/-! # ZOOK: the honest run of the stage script

The script `stage` is the mask round, `K` sumcheck rounds, two glue scripts that make no move,
and the code switch. This file computes its honest run, says what the verifier observes of it, and
shows that the observed run has the distribution of the stage of `ZeroKnowledge/Protocol.lean`.

## Main definitions

* `stageObservation`: what the verifier sees of a stage.
* `stagePreVec`: a stage up to the randomness of the next encoding, on the witness of the script.

## Main statements

* `scriptRun_foldOutput`, `scriptRun_toSwitch`: the glue scripts make no move.
* `evalClaim_stage`: the claim of a stage on the transcript of the honest prover.
* `stage_run_evalDistEq`: the observed run of the script has the distribution of
  `Execution.fresh (stagePre …)`.
* `stage_run_evalDistEq_fresh`: a stage has fresh output, in the witness types of the script.
* `evalClaim_stage_snd`: the output word of a stage is the word that the observation records.
* `stagePreVec_valid`: a stage maps true claims to true claims.
* `stage_hvzk`: the stage script is honest-verifier zero-knowledge on true claims and fresh input
  words.

## Correspondence with [CFW26]

* `stage_run_evalDistEq`: the honest prover of Theorem 9.12.
* `stage_hvzk`: Theorem 9.12, for the script.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

variable {R M ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {«Σ₂» : Type}
  {K ℓ a r K' ℓ' a' r' dₘ dₛ rood w t tood : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze]

omit [DecidableEq M] [SampleableType Ch] [SampleableType R] [SampleableType ι] in
/-- The honest run of `foldOutput`: no move. -/
theorem scriptRun_foldOutput (m : Fin dₘ → M) (x : RoundStatement M St Ch K)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (wit : FoldedWitness R ℓ a dₘ dₛ r) :
    scriptRun (foldOutput (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ)
      (a := a) (dₛ := dₛ) (r := r) m) x y wit = pure (PUnit.unit, wit) := by
  simp only [scriptRun, coreRun, foldOutput, withInputOracles, drawnRunAux_finish,
    drawnRunAux_proverUpdate, pure_bind, map_pure]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] [SampleableType Ch] [SampleableType R]
  [SampleableType ι] in
/-- The honest run of `toSwitch`: no move. -/
theorem scriptRun_toSwitch (x : OutputStatement M St R Ch K dₘ)
    (y : InterleavedWord ι (Fin w → M) 0) (wit : FoldedWitness R ℓ a dₘ dₛ r) :
    scriptRun (toSwitch (ι := ι) (w := w) (M := M) (St := St) (R := R) (Ch := Ch) (K := K)
      (dₘ := dₘ) (ℓ := ℓ) (a := a) (dₛ := dₛ) (r := r)) x y wit =
      pure (PUnit.unit, plusWitness wit) := by
  simp only [scriptRun, coreRun, toSwitch, withInputOracles, drawnRunAux_finish,
    drawnRunAux_proverUpdate, pure_bind, map_pure]

section Stage

variable {d : ℕ}

/-- What the verifier sees of a stage: the view of the sumcheck, the positions at which the code
switch reads the folded word with the columns of the input word under them, and the view of the
code switch. The verifier makes no direct query to the input word. The output word is the new
word. -/
def stageObservation :
    Observation (M × St) ι (BHypercube (K + 0) → Fin w → M)
      (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)
      (CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M)
        (SwitchView M Dood Dze tood) t) 0 ι' (BHypercube K' → «Σ₂») :=
  fun _ y tr ↦
    let s := Generic.Transcript.split (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr
    let rs := repeatSplit (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K s.2
    (((s.1.1, s.1.2.1, fun i ↦ (rs.1 i).2.1, fun i ↦ (rs.1 i).1),
      (rs.2.2.2.2.1.1, fun i ↦ y (rs.2.2.2.2.1.1 i)),
      (rs.2.2.1, rs.2.2.2.1, rs.2.2.2.2.1.2)), Fin.elim0, rs.2.1)

omit [SampleableType Ch] [SampleableType ι] [SampleableType Dood] [SampleableType Dze] in
/-- The claim of a stage on the transcript of the honest prover. -/
theorem evalClaim_stage (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (μ : M) (st : St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (wit : FoldedWitness R ℓ a dₘ (d + 2) r) (μt : M) (ε : Ch) (γ : Fin K → Ch)
    (g : ι' → BHypercube K' → «Σ₂») (ρood : Dood) (ys : Fin tood → M) (c : (Fin t → ι) × Dze) :
    (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze (μ, st)).evalClaim y
      (Generic.Transcript.append (maskProtocolSpec M Ch)
        (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
          (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood))
        ⟨μt, ⟨ε, PUnit.unit⟩⟩
        (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
          (roundTranscripts m sl slₐ st ε wit K γ) ⟨g, ⟨ρood, ⟨ys, ⟨c, PUnit.unit⟩⟩⟩⟩)) =
      (((switchClaims (finalClaim K (μt + μ <• (ε : R)) (fun i ↦ (γ i : R))
          (honestRounds m sl slₐ st ε K (Fin.elim0 : Fin 0 → Ch) wit γ)) ys
          (fun i ↦ fun j ↦ fold K y (fun i ↦ (γ i : R)) (c.1 i) Fin.elim0 j) ᵥ⋆ ze c.2) 0,
        switchState (((st, γ), ε), ((fun i ↦ (γ i : R)), m)) ρood c.1 c.2), g) := by
  have h_stage : stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze (μ, st) =
      (maskRound m (μ, st)).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
          (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
            codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
              (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z)) :=
    rfl
  rw [h_stage]
  refine (evalClaim_bind _ _ _ _ _).trans ?_
  refine (evalClaim_repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
    (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
    (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
    (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K _ _ _ _ _ _).trans ?_
  have h_cl := roundsClaim_sumcheckRound (ι := ι) («Σ» := Fin w → M) m sl slₐ
    (μt + μ <• (ε : R)) st ε y wit K γ
  have h_mask : (maskRound (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ)
      (a := a) (dₛ := d + 2) (r := r) m (μ, st)).evalClaim y ⟨μt, ⟨ε, PUnit.unit⟩⟩ =
      (((μt + μ <• (ε : R), st, ε), Fin.elim0), y) := rfl
  rw [h_mask, h_cl]
  refine (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done) _ _ _ PUnit.unit _).trans ?_
  refine (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done) _ _ _ PUnit.unit _).trans ?_
  have h_cs := eval_codeSwitch (ι := ι) (St := SumcheckState M St R Ch K dₘ)
    (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
    (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))
    (finalClaim K (μt + μ <• (ε : R)) (fun i ↦ (γ i : R))
      (honestRounds m sl slₐ st ε K (Fin.elim0 : Fin 0 → Ch) wit γ))
    (((st, γ), ε), ((fun i ↦ (γ i : R)), m))
    (fun z ↦ fold K y (fun i ↦ (γ i : R)) z Fin.elim0) g ρood ys c
  exact congrArg (fun e ↦ (e.2.1, e.2.2)) h_cs

/-- The observed run of the script of a stage has the distribution of `Execution.fresh` of
`stagePre`, at the witness whose randomness is read as a mask and seeds. The comparison is on the
view, the queries, the output statement and the output word. -/
theorem stage_run_evalDistEq [SampleableType (Rows R K' r')]
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ (d + 2) r) :
    (fun e ↦ (e.view, e.queries, e.stmt, e.under)) <$>
      (scriptExecution (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze) stageObservation
        (fun _ u ↦ u)).run x y wit =ᵈ
    (fun e ↦ (e.view, e.queries, e.stmt, e.under)) <$>
      (Execution.fresh (stagePre (Ch := Ch) m sl slₐ
        (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R)
          (j : Fin (2 ^ K' * ℓ' + 2 ^ K' * a')) ↦ G (Fin.cast h_dim.symm j)) zeood ze)
        (maskedEnc (k := K') Enc_C₂)).run x y (wit.1, maskSeed R K dₘ (d + 2) r wit.2) := by
  obtain ⟨μ, st⟩ := x
  have h_stage : scriptRun (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze) (μ, st) y wit =
      scriptRun (p := stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)
        (fun x ↦ (maskRound m x).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
          (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
            codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
              (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z))) (μ, st) y wit :=
    rfl
  simp only [scriptExecution]
  rw [h_stage, scriptRun_bind, scriptRun_maskRound]
  simp only [scriptRun_repeatUp, scriptRun_done_bind, scriptRun_foldOutput, scriptRun_toSwitch,
    scriptRun_codeSwitch, bind_assoc, pure_bind, map_bind, map_pure]
  simp only [Execution.fresh, stagePre, sumcheckExecution, switchPre, bind_assoc, pure_bind,
    map_bind, map_pure]
  refine EvalDistEq.bind_right _ fun ε ↦ ?_
  have h_r := roundsRun_sumcheckRound (ι := ι) («Σ» := Fin w → M) m sl slₐ
    ((∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) + μ <• (ε : R)) st ε y
    (initWitness wit) K
  refine (h_r.bind_left _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun γ ↦ ?_
  rw [SampleableType.uniformSample_prod_eq_bind (Fin rood → R),
    SampleableType.uniformSample_prod_eq_bind (Fin t → ι) Dze]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun ood ↦ ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρood ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun Q ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρ ↦ ?_)
  have h_bij := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (maskSeed R K' dₘ (d + 2) r').bijective
  refine EvalDistEq.trans ?_ (h_bij.bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun rnd ↦ ?_
  refine Eq.subst (motive := fun z ↦ _ =ᵈ z) ?_ EvalDistEq.rfl
  congr 1
  rw [evalClaim_stage]
  simp only [stageObservation, Generic.Transcript.split_append, repeatSplit_repeatJoin,
    roundTranscripts]
  have h_view : maskView m ((maskSeed R K dₘ (d + 2) r) wit.2).1 ε γ
      (sumcheckClaim m sl slₐ (μ, st) wit.1 ε γ) =
      (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R), ε, γ,
        honestRounds m sl slₐ st ε K (Fin.elim0 : Fin 0 → Ch) (initWitness wit) γ) := by
    unfold maskView
    rw [maskRounds_add_sumcheckClaim m sl slₐ (μ, st) wit.1 _ (witnessSeed wit) ε γ, ← sum_U]
    rfl
  rw [h_view]
  simp only [sumcheckStmt, sumcheckWit, sumcheckAns_eq_fold]
  rfl

/-- A stage up to the randomness of the next encoding, on the witness of the script: the
randomness is one vector, read as a mask and the seeds of the rows. -/
def stagePreVec (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → BHypercube K → Fin w → M) (wit : MaskedWitness R K ℓ a dₘ (d + 2) r) :
    ProbComp (CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M)
        (SwitchView M Dood Dze tood) t × (Fin 0 → ι) ×
      (M × StageState M St R Ch ι Dood Dze K dₘ t tood w) ×
        (Fin (2 ^ K' * ℓ' + 2 ^ K' * a') → R)) :=
  stagePre (Ch := Ch) m sl slₐ
    (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R)
      (j : Fin (2 ^ K' * ℓ' + 2 ^ K' * a')) ↦ G (Fin.cast h_dim.symm j)) zeood ze x y
    (wit.1, maskSeed R K dₘ (d + 2) r wit.2)

/-- **A stage has fresh output.** The observed run of the script of a stage has the distribution of
`Execution.fresh` of `stagePreVec`: the randomness of the next word is used nowhere else. -/
theorem stage_run_evalDistEq_fresh
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ (d + 2) r) :
    (scriptExecution (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze) stageObservation
      (fun _ u ↦ u)).run x y wit =ᵈ
    (Execution.fresh (stagePreVec (Ch := Ch) (ι := ι) m sl slₐ h_dim zeood ze)
      (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂))).run x y wit := by
  obtain ⟨μ, st⟩ := x
  have h_stage : scriptRun (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze) (μ, st) y wit =
      scriptRun (p := stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)
        (fun x ↦ (maskRound m x).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
          (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
            codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
              (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z))) (μ, st) y wit :=
    rfl
  simp only [scriptExecution]
  rw [h_stage, scriptRun_bind, scriptRun_maskRound]
  simp only [scriptRun_repeatUp, scriptRun_done_bind, scriptRun_foldOutput, scriptRun_toSwitch,
    scriptRun_codeSwitch, bind_assoc, pure_bind, map_bind, map_pure]
  simp only [Execution.fresh, stagePreVec, stagePre, sumcheckExecution, switchPre, bind_assoc,
    pure_bind]
  refine EvalDistEq.bind_right _ fun ε ↦ ?_
  have h_r := roundsRun_sumcheckRound (ι := ι) («Σ» := Fin w → M) m sl slₐ
    ((∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) + μ <• (ε : R)) st ε y
    (initWitness wit) K
  refine (h_r.bind_left _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun γ ↦ ?_
  rw [SampleableType.uniformSample_prod_eq_bind (Fin rood → R),
    SampleableType.uniformSample_prod_eq_bind (Fin t → ι) Dze]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun ood ↦ ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρood ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun Q ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρ ↦ ?_)
  refine EvalDistEq.bind_right _ fun rnd ↦ ?_
  refine Eq.subst (motive := fun z ↦ _ =ᵈ z) ?_ EvalDistEq.rfl
  congr 1
  rw [evalClaim_stage]
  simp only [stageObservation, Generic.Transcript.split_append, repeatSplit_repeatJoin,
    roundTranscripts]
  have h_view : maskView m ((maskSeed R K dₘ (d + 2) r) wit.2).1 ε γ
      (sumcheckClaim m sl slₐ (μ, st) wit.1 ε γ) =
      (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R), ε, γ,
        honestRounds m sl slₐ st ε K (Fin.elim0 : Fin 0 → Ch) (initWitness wit) γ) := by
    unfold maskView
    rw [maskRounds_add_sumcheckClaim m sl slₐ (μ, st) wit.1 _ (witnessSeed wit) ε γ, ← sum_U]
    rfl
  rw [h_view]
  simp only [sumcheckStmt, sumcheckWit, sumcheckAns_eq_fold]
  rfl

omit [SampleableType Ch] [SampleableType ι] [SampleableType Dood] [SampleableType Dze] in
/-- The output word of a stage is the new word of its transcript, which is what `stageObservation`
puts under the output positions. -/
theorem evalClaim_stage_snd (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (tr : OracleTranscript (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)) :
    ((stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze x).evalClaim y tr).2 =
      fun q ↦ (stageObservation (ι := ι) (ι' := ι') (Ch := Ch) (Dood := Dood) (Dze := Dze)
        (K := K) (K' := K') (d := d) (t := t) (tood := tood) (w := w) (M := M) (St := St)
        («Σ₂» := «Σ₂») x y tr).2.2 q := by
  have h_stage : stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze x =
      (maskRound m x).bind
        (repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
          (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
          (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
          (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
          K (fun j x ↦ sumcheckRound m sl slₐ j x)
          (fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
            codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
              (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z)) :=
    rfl
  have h_tr := Generic.Transcript.append_split (maskProtocolSpec M Ch)
    (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
      (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr
  have h_rs := repeatJoin_repeatSplit (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
    K (Generic.Transcript.split (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr).2
  conv_lhs => rw [← h_tr, ← h_rs, h_stage]
  refine (congrArg Prod.snd (evalClaim_bind _ _ _ _ _)).trans ?_
  refine (congrArg Prod.snd (evalClaim_repeatUp (m := .oracle)
    (T := fun j ↦ RoundStatement M St Ch j)
    (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
    (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
    (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K _ _ _ _ _ _)).trans ?_
  refine (congrArg Prod.snd (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done)
    _ _ _ PUnit.unit _)).trans ?_
  refine (congrArg Prod.snd (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done)
    _ _ _ PUnit.unit _)).trans ?_
  rfl

omit [DecidableEq M] in
/-- **Completeness of a stage**, on the witness of the script: on a true claim, the honest run of a
stage outputs a true claim. -/
theorem stagePreVec_valid
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (rnd : Fin ((K + 1) * p dₘ (d + 2) + 2 ^ K * r) → R)
    (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    ∀ out ∈ support (stagePreVec (Ch := Ch) m sl slₐ h_dim zeood ze x
        (Function.uncurry (Enc_C_flat' (k := K) Enc_C) (f, rnd)) (f, rnd)),
      ⟪castForm h_dim.symm (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)
        out.2.2.1.2 0, out.2.2.2⟫ = out.2.2.1.1 :=
  stagePre_valid h_central h_d Enc_C sl slₐ m h_dim zeood ze h_central_ze x f
    (maskSeed R K dₘ (d + 2) r rnd) h_x

section ZeroKnowledge

variable {t' : ℕ} [SampleableType ι'] [SampleableType (Rows R K r)] [SampleableType (Rows R K' r')]

/-- **Zero knowledge of the stage script.** On a true claim and a fresh input word, the simulated
view of `stageSimulator` is at distance at most `2^K ζ + (ζ_C' + ζ_ze)` from the observed honest
run of the script `stage`. The simulator makes `t` uniform queries to the input word. -/
theorem stage_hvzk (m : Fin dₘ → M)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    {simC : (Fin t → ι) → ProbComp (Fin t → Fin w → M)} {ζ : ℝ}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (h_zk : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t simC ζ)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    {simze : ProbComp (Dood × (Fin tood → M))}
    {simC' : (Fin t' → ι') → ProbComp (Fin t' → BHypercube K' → «Σ₂»)} {ζze ζC' : ℝ}
    (h_ze : IsPrivateZeroEvader (R := R) (n := ℓ + a + p dₘ (d + 2) + r) zeood simze ζze)
    (h_C' : IsZKEncoding (maskedEnc (k := K') Enc_C₂) t' simC' ζC') {S O : Type}
    (D : UniformQuery (M × StageState M St R Ch ι Dood Dze K dₘ t tood w) ι'
      (BHypercube K' → «Σ₂») t' S O)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    HVZKOn (scriptExecution (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze)
        stageObservation (fun _ u ↦ u)) D
      (stageSimulator (Ch := Ch) (d := d) m
        (fun (x : M × St) ε γ ↦ baseRounds K (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns ze simze simC' D) Fin.elim0 x
      (freshInput (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) f)
      (2 ^ K * ζ + (ζC' + ζze)) := by
  have h_central : ∀ (c : Ch) (y : R), (c : R) * y = y * c := fun c y ↦ (h_Ch c y).eq
  have h_old := stageExecution_hvzk m Enc_C h_m h_Ch h_zk (sumcheckClaim m sl slₐ)
    (fun (x : M × St) ε γ ↦ baseRounds K (x.1 <• (ε : R)) fun j ↦ (γ j : R))
    (sumcheckStmt m) (fun _ ↦ sumcheckWit) sumcheckAns (maskedEnc (k := K') Enc_C₂)
    (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R)
      (j : Fin (2 ^ K' * ℓ' + 2 ^ K' * a')) ↦ G (Fin.cast h_dim.symm j)) zeood ze h_ze h_C' D x f
    fun ε γ ↦ ⟨x.1 <• (ε : R), sumcheckClaim_consistent h_central h_d sl slₐ m x f h_x ε γ,
      consistent_baseRounds _ _ _⟩
  rw [stageExecution_eq_fresh_stagePre] at h_old
  have h_vec := HVZKOn.fresh_equiv (maskSeed R K dₘ (d + 2) r) (maskSeed R K' dₘ (d + 2) r') h_old
  exact HVZKOn.of_run_evalDistEq
    (E := Execution.fresh (stagePreVec (Ch := Ch) (ι := ι) m sl slₐ h_dim zeood ze)
      (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂))) rfl
    (fun y w ↦ stage_run_evalDistEq_fresh m sl slₐ Enc_C₂ h_dim zeood ze x y w) h_vec

end ZeroKnowledge

end Stage

end Zook
