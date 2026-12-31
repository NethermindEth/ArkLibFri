/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptCodeSwitch
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptSumcheckZK

/-! # ZOOK: zero knowledge of the stage script

Theorem 9.12 of [CFW26], the zero-knowledge part, for the honest run of the script `stage`. The
script is the mask round, `K` sumcheck rounds, two glue scripts that make no move, and the code
switch. Its observed honest run is the composition of the observed honest runs of the scripts
`sumcheckSwitch` and `codeSwitch` (`stage_run_eq_comp`). Zero knowledge follows from Lemma 6.5,
Lemma 9.10 and the composition theorem (Theorem 4.7): the code switch is zero-knowledge on every
input, so the sumcheck need not have fresh output.

## Main definitions

* `stageObservation`: what the verifier sees of a stage.
* `stageSimulator`: the simulator of a stage.

## Main statements

* `evalClaim_stage_eq`: the claim of a stage is the claim of the code switch, from the claim of
  the sumcheck.
* `stage_run_eq_comp`: the observed run of a stage is the composition of those of the sumcheck
  and of the code switch.
* `evalClaim_stage_snd`: the output word of a stage is the word that the observation records.
* `stage_hvzk`: the stage script is honest-verifier zero-knowledge on true claims and fresh input
  words.
* `stage_hasFreshOutput`: the stage script has fresh output.
* `stage_valid`: the honest run of the stage script maps true claims to true claims.

## Correspondence with [CFW26]

* `stageSimulator`, `stage_hvzk`, `stage_hasFreshOutput`, `stage_valid`: Theorem 9.12.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

section Simulator

variable {R M ι ι' «Σ'» X St' Dood Dze S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {k dₘ d w t t' tood : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType ι] [SampleableType ι'] [SampleableType R]
  [SampleableType Dze]

/-- The simulator of a stage: the simulator of the sumcheck for the distinguisher that runs the
simulator of the code switch. -/
def stageSimulator (m : Fin dₘ → M)
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → M × St')
    (ans : M × St' → (BHypercube k → Fin w → M) → Fin w → M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (simze : ProbComp (Dood × (Fin tood → M)))
    (simC' : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»))
    (D : UniformQuery (M × SwitchState St' Dood ι Dze t tood w) ι' «Σ'» t' S O) :=
  (sumcheckSimulator m base stmtOut ans (switchSimulator ze simze simC' D)).comp
    (b₂ := t) (V₁ := SumcheckView M Ch k d) (V₂ := SwitchView M Dood Dze tood) id

end Simulator

section Stage

variable {R M ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {«Σ₂» : Type}
  {K ℓ a r K' ℓ' a' r' dₘ rood w t tood d : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze]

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
/-- The claim of a stage is the claim of the code switch, from the claim of the sumcheck. -/
theorem evalClaim_stage_eq (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (μ : M) (st : St) (y : InterleavedWord ι (Fin w → M) (K + 0)) (μt : M) (ε : Ch)
    (trs : Fin K → OracleTranscript (roundProtocolSpec M Ch (d + 2)))
    (trc : OracleTranscript
      (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) :
    (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze (μ, st)).evalClaim y
      (Generic.Transcript.append (maskProtocolSpec M Ch)
        (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
          (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood))
        ⟨μt, ⟨ε, PUnit.unit⟩⟩
        (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K trs trc)) =
      (codeSwitch (ι := ι) (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
        (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))
        ((sumcheckSwitch (r := r) (ℓ := ℓ) (a := a) m sl slₐ (μ, st)).evalClaim y
          (Generic.Transcript.append (maskProtocolSpec M Ch)
            (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
              OracleProtocolSpec.done)
            ⟨μt, ⟨ε, PUnit.unit⟩⟩
            (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K trs
              PUnit.unit))).1).evalClaim
        ((sumcheckSwitch (r := r) (ℓ := ℓ) (a := a) m sl slₐ (μ, st)).evalClaim y
          (Generic.Transcript.append (maskProtocolSpec M Ch)
            (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
              OracleProtocolSpec.done)
            ⟨μt, ⟨ε, PUnit.unit⟩⟩
            (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K trs
              PUnit.unit))).2 trc := by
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
  rw [evalClaim_sumcheckSwitch, h_stage]
  refine (evalClaim_bind _ _ _ _ _).trans ?_
  refine (evalClaim_repeatUp (m := .oracle) (T := fun j ↦ RoundStatement M St Ch j)
    (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
    (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
    (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K _ _ _ _ _ _).trans ?_
  refine (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done) _ _ _ PUnit.unit _).trans ?_
  refine (evalClaim_bind (m := .oracle) (p₁ := OracleProtocolSpec.done) _ _ _ PUnit.unit _).trans ?_
  rfl

/-- **A stage is the sumcheck followed by the code switch.** The observed honest run of the
script `stage` is the composition of the observed honest runs of the scripts `sumcheckSwitch` and
`codeSwitch`. -/
theorem stage_run_eq_comp
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : InterleavedWord ι (Fin w → M) (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ (d + 2) r) :
    (scriptExecution (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze) stageObservation
      (fun _ u ↦ u)).run x y wit =
    ((scriptExecution (sumcheckSwitch (Ch := Ch) m sl slₐ) sumcheckObservation sumcheckAns).comp
      (scriptExecution (codeSwitch (ι := ι)
        (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
        (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))) switchObservation
        (fun _ u ↦ u))).run x y wit := by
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
  simp only [scriptExecution, Execution.comp]
  rw [h_stage, h_s, scriptRun_bind, scriptRun_bind, scriptRun_maskRound]
  simp only [scriptRun_repeatUp, scriptRun_done_bind, scriptRun_foldOutput, scriptRun_toSwitch,
    bind_assoc, pure_bind, map_bind, map_pure, bind_map_left]
  refine bind_congr fun ε ↦ ?_
  rw [roundsRun_eq_map_roundsClaim]
  simp only [bind_map_left]
  refine bind_congr fun s ↦ ?_
  have h_E (trc : OracleTranscript
      (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) :=
    evalClaim_stage_eq m sl slₐ Enc_C₂ h_dim zeood ze μ st y
      (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) ε s.1 trc
  have h_S := evalClaim_sumcheckSwitch (r := r) (ℓ := ℓ) (a := a) m sl slₐ μ st y
    (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) ε s.1
  have h_M := evalClaim_maskRound (ι := ι) (w := w) (ℓ := ℓ) (a := a) (r := r) (dₛ := d + 2)
    m μ st y (∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)) ε
  simp only [h_E, h_S, h_M,
    evalClaim_foldOutput, evalClaim_toSwitch, roundsClaim_sumcheckRound_snd, stageObservation,
    sumcheckObservation, switchObservation, Generic.Transcript.split_append,
    repeatSplit_repeatJoin, sumcheckAns_eq_fold]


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
  have h_C'' : IsZKEncoding (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂)) t' simC' ζC' :=
    h_C'.congr_rand (maskSeed R K' dₘ (d + 2) r')
  refine HVZKOn.of_run_evalDistEq
    (E := (scriptExecution (sumcheckSwitch (Ch := Ch) m sl slₐ) sumcheckObservation
      sumcheckAns).comp (scriptExecution (codeSwitch (ι := ι)
        (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
        (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))) switchObservation (fun _ u ↦ u)))
    rfl (fun y w ↦ by rw [stage_run_eq_comp]) ?_
  exact HVZKOn.comp
    (sumcheckSwitch_hvzk m Enc_C h_m h_Ch h_d h_zk sl slₐ (switchSimulator ze simze simC' D) x f
      h_x)
    fun _ _ e₁ _ ↦ codeSwitch_hvzk (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂)))
      (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R)
        (j : Fin (2 ^ K' * ℓ' + 2 ^ K' * a')) ↦ G (Fin.cast h_dim.symm j))
      (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂)) (fun _ ↦ rfl) zeood ze h_ze h_C'' D
      e₁.stmt _ e₁.wit

end ZeroKnowledge

/-- **A stage has fresh output**, because the code switch has. -/
theorem stage_hasFreshOutput (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) (x : M × St) :
    (scriptExecution (stage (Ch := Ch) (ι := ι) m sl slₐ Enc_C₂ h_dim zeood ze) stageObservation
      (fun _ u ↦ u)).HasFreshOutput (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂)) x :=
  Execution.HasFreshOutput.of_run_eq
    (fun y w ↦ stage_run_eq_comp m sl slₐ Enc_C₂ h_dim zeood ze x y w)
    (Execution.HasFreshOutput.comp _ (fun x₂ ↦ codeSwitch_hasFreshOutput _
      (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R)
        (j : Fin (2 ^ K' * ℓ' + 2 ^ K' * a')) ↦ G (Fin.cast h_dim.symm j))
      _ (fun _ ↦ rfl) zeood ze x₂) x)


/-- **Completeness of a stage**, on the honest run of the script: on a true claim and an input
word of the code, the output claim is true of the output message. -/
theorem stage_valid
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (rnd : Fin ((K + 1) * p dₘ (d + 2) + 2 ^ K * r) → R)
    (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    ∀ e ∈ support ((scriptExecution (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze)
        stageObservation (fun _ u ↦ u)).run x
        (Function.uncurry (Enc_C_flat' (k := K) Enc_C) (f, rnd)) (f, rnd)),
      ⟪castForm h_dim.symm (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)
        e.stmt.2 0, e.wit.1⟫ = e.stmt.1 := by
  intro e h_e
  rw [stage_run_eq_comp] at h_e
  simp only [Execution.comp, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at h_e
  obtain ⟨e₁, h_e₁, e₂, h_e₂, rfl⟩ := h_e
  rw [support_eq_of_evalDistEq (sumcheckSwitch_run_evalDistEq m sl slₐ x _ (f, rnd))] at h_e₁
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop] at h_e₁
  obtain ⟨ε, -, γ, -, rfl⟩ := h_e₁
  dsimp only at h_e₂ ⊢
  simp only [scriptExecution, scriptRun_codeSwitch, map_bind, map_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at h_e₂
  obtain ⟨fresh, -, ρood, -, c, -, rfl⟩ := h_e₂
  obtain ⟨h_y, h_claim⟩ := sumcheck_exact h_central h_d Enc_C sl slₐ m x f
    (maskSeed R K dₘ (d + 2) r rnd).1 (maskSeed R K dₘ (d + 2) r rnd).2 h_x ε γ
  dsimp only at h_y h_claim ⊢
  rw [evalClaim_codeSwitch]
  dsimp only
  rw [innerProd_castForm h_dim,
    honest_codeSwitch (plusEnc Enc_C) (sumcheckForm m sl slₐ) zeood ze h_central_ze, h_claim,
    ← h_y]
  rfl

end Stage

end Zook
