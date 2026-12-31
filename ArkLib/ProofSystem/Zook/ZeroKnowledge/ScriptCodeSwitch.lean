/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitchSoundness
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.CodeSwitch
public import ArkLib.Interactive.Security.UniformQueryZK.Script

/-! # ZOOK: zero knowledge of the code-switch script

Lemma 9.10 of [CFW26] for the honest run of the script `codeSwitch`, as it is observed by
`switchObservation`. The script draws the randomness of the new encoding first. Nothing but the
new word depends on it, so the code switch has fresh output (`codeSwitch_hasFreshOutput`).

## Main statements

* `scriptRun_codeSwitch`: the honest run of the script.
* `evalClaim_codeSwitch`: the claim of the script on a transcript.
* `codeSwitch_hvzk`: the script is honest-verifier zero-knowledge on every input.
* `codeSwitch_hasFreshOutput`: the script has fresh output.

## Correspondence with [CFW26]

* `scriptRun_codeSwitch`: the honest run of Construction 9.9.
* `codeSwitch_hvzk`, `codeSwitch_hasFreshOutput`: Lemma 9.10.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

variable {R M «Σ'» ι ι' St Dood Dze N : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [SampleableType R] [SampleableType ι] [SampleableType ι'] [SampleableType Dood]
  [SampleableType Dze]
  {ℓ r rood r' w t t' tood : ℕ} {W' : Type}

omit [SampleableType ι'] in
/-- The honest run of the code switch: the randomness of the new message and of its encoding, the
out-of-domain sample, then the queried positions with the batching randomness. -/
theorem scriptRun_codeSwitch (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W')
    (x : M × St) (y : ι → Fin w → M) (wit : (Fin ℓ → R) × (Fin r → R)) :
    scriptRun (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next) x y wit = (do
      let fresh ← $ᵗ ((Fin rood → R) × (Fin r' → R))
      let ρood ← $ᵗ Dood
      let c ← $ᵗ ((Fin t → ι) × Dze)
      pure ((⟨Enc_C' (switchMessage wit fresh.1, fresh.2), ⟨ρood,
        ⟨zeood ρood ⋆ᵥ switchMessage wit fresh.1, ⟨c, PUnit.unit⟩⟩⟩⟩ :
          OracleTranscript (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood)),
        next (switchMessage wit fresh.1, fresh.2))) := by
  simp only [scriptRun, coreRun, codeSwitch, withInputOracles, drawnRunAux_sendOracle,
    drawnRunAux_send_oracle, drawnRunAux_challenge_oracle, drawnRunAux_finish,
    drawnRunAux_proverUpdate, codeSwitchProtocolSpec,
    childDraw_uniformDraw_message, childDraw_uniformDraw_oracle, childDraw_uniformDraw_challenge,
    pure_bind, bind_assoc, map_bind, map_pure, bind_map_left]
  rfl

/-- What the verifier sees of the code switch: the view `SwitchView`, its queries to the input
word, and the new word, which is the output word. -/
def switchObservation :
    Observation (M × St) ι (Fin w → M) (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood)
      (SwitchView M Dood Dze tood) t ι' «Σ'» :=
  fun _ _ tr ↦ ((tr.2.1, tr.2.2.1, tr.2.2.2.1.2), tr.2.2.2.1.1, tr.1)

omit [SampleableType R] [SampleableType ι] [SampleableType ι'] [SampleableType Dood]
  [SampleableType Dze] in
/-- The claim of the code switch on a transcript. -/
theorem evalClaim_codeSwitch [SampleableType R]
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W')
    (x : M × St) (y : ι → Fin w → M) (g : ι' → «Σ'») (ρood : Dood) (ys : Fin tood → M)
    (c : (Fin t → ι) × Dze) :
    (codeSwitch (ι := ι) Enc_C' zeood ze next x).evalClaim y ⟨g, ⟨ρood, ⟨ys, ⟨c, PUnit.unit⟩⟩⟩⟩ =
      (((switchClaims x.1 ys (fun i ↦ y (c.1 i)) ᵥ⋆ ze c.2) 0, switchState x.2 ρood c.1 c.2),
        g) :=
  congrArg (fun e ↦ (e.2.1, e.2.2)) (eval_codeSwitch (ι := ι) Enc_C' zeood ze next x.1 x.2 y g
    ρood ys c)

/-- **Zero knowledge of the code switch.** Let the new encoding be zero-knowledge for `t'` queries
with error `ζ_C'` and let the out-of-domain zero-evader be private with error `ζ_ze`. On every input
and for every distinguisher that makes `t'` uniform queries, the simulated view is at distance at
most `ζ_C' + ζ_ze` from the extended view of the script's honest run. -/
theorem codeSwitch_hvzk {S O : Type}
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (toMsg : (Fin (ℓ + r + rood) → R) → N) (Enc'' : N × (Fin r' → R) → ι' → «Σ'»)
    (h_enc : ∀ z, Enc_C' z = Enc'' (toMsg z.1, z.2))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    {simze : ProbComp (Dood × (Fin tood → M))}
    {simC : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»)} {ζze ζC : ℝ}
    (h_ze : IsPrivateZeroEvader (R := R) (n := ℓ + r) zeood simze ζze)
    (h_C : IsZKEncoding Enc'' t' simC ζC)
    (D : UniformQuery (M × SwitchState St Dood ι Dze t tood w) ι' «Σ'» t' S O)
    (x : M × St) (y : ι → Fin w → M) (wit : (Fin ℓ → R) × (Fin r → R)) :
    HVZKOn (scriptExecution (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze
        fun z ↦ (toMsg z.1, z.2)) switchObservation (fun _ u ↦ u)) D
      (switchSimulator ze simze simC D) id x (pure (y, wit)) (ζC + ζze) := by
  obtain ⟨μ, st⟩ := x
  unfold HVZKOn
  rw [pure_bind, pure_bind]
  refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq ?_ EvalDistEq.rfl)
    (switchView_tvDist_le Enc'' toMsg zeood ze h_ze h_C D (μ, st) y wit)
  have h_eval (g : ι' → «Σ'») (ρood : Dood) (ys : Fin tood → M) (Q : Fin t → ι) (ρ : Dze) :=
    eval_codeSwitch (ι := ι) Enc_C' zeood ze (fun z ↦ (toMsg z.1, z.2)) μ st y g ρood ys (Q, ρ)
  simp only [Execution.extView, scriptExecution, scriptRun_codeSwitch, switchObservation,
    switchTail, encAnswers, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind,
    map_bind, map_pure, evalClaim, h_eval, h_enc]
  refine EvalDistEq.bind_right _ fun ood ↦ ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρood ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun Q ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ρ ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun d ↦ ?_)
  exact EvalDistEq.bind_bind_swap _ _ _

omit [SampleableType ι'] in
/-- **The code switch has fresh output.** The new word is the encoding of the new message under
randomness that is used nowhere else. -/
theorem codeSwitch_hasFreshOutput
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (toMsg : (Fin (ℓ + r + rood) → R) → N) (Enc'' : N × (Fin r' → R) → ι' → «Σ'»)
    (h_enc : ∀ z, Enc_C' z = Enc'' (toMsg z.1, z.2))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) (x : M × St) :
    (scriptExecution (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze fun z ↦ (toMsg z.1, z.2))
      switchObservation (fun _ u ↦ u)).HasFreshOutput Enc'' x := by
  obtain ⟨μ, st⟩ := x
  intro y wit
  have h_eval (g : ι' → «Σ'») (ρood : Dood) (ys : Fin tood → M) (Q : Fin t → ι) (ρ : Dze) :=
    eval_codeSwitch (ι := ι) Enc_C' zeood ze (fun z ↦ (toMsg z.1, z.2)) μ st y g ρood ys (Q, ρ)
  simp only [scriptExecution, Execution.fresh, Execution.forgetRand, scriptRun_codeSwitch,
    switchObservation, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind,
    map_bind, map_pure, evalClaim, h_eval, h_enc]
  refine EvalDistEq.bind_right _ fun ood ↦ ?_
  refine EvalDistEq.symm ?_
  refine (EvalDistEq.bind_right _ fun rnd ↦ EvalDistEq.bind_right _ fun ρood ↦
    EvalDistEq.bind_right _ fun Q ↦ EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun rnd ↦ EvalDistEq.bind_right _ fun ρood ↦
    EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun rnd ↦ EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_const _ _

end Zook
