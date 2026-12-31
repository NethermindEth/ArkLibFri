/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Base
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Base
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptView

/-! # ZOOK: zero knowledge of the base-case script

Lemma 7.3 of [CFW26] for the honest run of the script `baseCase` itself. The observed execution
`scriptExecution baseCase baseObservation` is perfect honest-verifier zero-knowledge on every input
of `R_{C,sl}` (`baseCase_hvzk`).

The observation is faithful (`baseObservation_isFaithful`): the view of the verifier that the
framework compiles from the script, with the log of its queries, is computed from it by
`baseDecode`. The base case is therefore perfect honest-verifier zero-knowledge for the view of
its verifier (`baseCase_viewHVZK`).

## Main definitions

* `baseObservation`: what the verifier sees of the base case.
* `baseDecode`: the view of the verifier and the log of its queries, from the observation.
* `noDistinguisher`: a distinguisher that makes no query.

## Main statements

* `scriptRun_baseCase`: the honest run of the base case.
* `baseCase_hvzk`: zero knowledge of the observed run.
* `verifierLog_baseCase`: the log of the queries of the verifier of the base case.
* `baseObservation_isFaithful`: the observation determines the verifier's view.
* `baseCase_viewHVZK`: zero knowledge for the view of the verifier.

## Correspondence with [CFW26]

* `scriptRun_baseCase`: the honest run of Construction 7.2.
* `baseCase_hvzk`, `baseCase_viewHVZK`: Lemma 7.3.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [SampleableType R] [SampleableType ι]
  {ℓ r t : ℕ} {Ch : Set R} [SampleableType Ch]

/-- The honest run of the base case: a uniform mask, the combination randomness and the
spot-check positions. -/
theorem scriptRun_baseCase (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (x : M × St)
    (y : ι → «Σ») (w : (Fin ℓ → R) × (Fin r → R)) :
    scriptRun (baseCase (Ch := Ch) (t := t) Enc_C sl) x y w = (do
      let mask ← $ᵗ ((Fin ℓ → R) × (Fin r → R))
      let γ ← $ᵗ Ch
      let Q ← $ᵗ (Fin t → ι)
      pure ((⟨Enc_C mask, ⟨(⟪sl x.2 0, mask.1⟫ : M), ⟨γ, ⟨(mask.1 + w.1 <• (γ : R),
        mask.2 + w.2 <• (γ : R)), ⟨Q, PUnit.unit⟩⟩⟩⟩⟩ :
          OracleTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t)), w, mask)) := by
  simp only [scriptRun, coreRun, baseCase, withInputOracles, drawnRunAux_sendOracle,
    drawnRunAux_send_oracle, drawnRunAux_challenge_oracle, drawnRunAux_finish, baseProtocolSpec,
    childDraw_uniformDraw_message, childDraw_uniformDraw_oracle, childDraw_uniformDraw_challenge,
    pure_bind, bind_assoc, map_bind, map_pure, bind_map_left]
  rfl

/-- What the verifier sees of the base case: the view `BaseView`, and its queries to the input
word at the spot-check positions. The base case has no output word. -/
def baseObservation :
    Observation (M × St) ι «Σ» (baseProtocolSpec R M «Σ» ι Ch ℓ r t) (BaseView R M «Σ» Ch ℓ r t) t
      Unit Unit :=
  fun _ _ tr ↦ ((tr.2.2.1, fun i ↦ tr.1 (tr.2.2.2.2.1 i), tr.2.1, tr.2.2.2.1), tr.2.2.2.2.1,
    fun _ ↦ ())

/-- **Zero knowledge of the base case.** On every input of `R_{C,sl}` and for every distinguisher,
the simulated view has the distribution of the extended view of the script's honest run. -/
theorem baseCase_hvzk {S O : Type} {t' : ℕ}
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St))
    (D : UniformQuery Unit Unit Unit t' S O)
    (μ : M) (st : St) (y : ι → «Σ») (f : Fin ℓ → R) (rnd : Fin r → R)
    (h : R_C_sl Enc_C sl μ st y f rnd) :
    HVZKOn (scriptExecution (baseCase (Ch := Ch) (t := t) Enc_C sl) baseObservation
        (fun _ _ ↦ ())) D (baseSimulator Enc_C sl D) id (μ, st) (pure (y, (f, rnd))) 0 := by
  obtain ⟨h_y, h_μ⟩ := h
  unfold HVZKOn
  rw [pure_bind, pure_bind]
  refine (discreteTVDist.eq_zero_of_evalDistEq ?_).le
  simp only [Execution.extView, scriptExecution, scriptRun_baseCase, baseObservation,
    UniformQuery.simView, baseSimulator, bind_assoc, pure_bind, map_bind, map_pure]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun γ ↦ ?_)
  have h_bij : Function.Bijective fun mask : (Fin ℓ → R) × (Fin r → R) ↦
      mask + (f, rnd) <• (γ : R) :=
    (Equiv.addRight ((f, rnd) <• (γ : R))).bijective
  refine EvalDistEq.trans ?_
    ((SampleableType.map_uniformSample_evalDistEq_of_bijective h_bij).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun mask ↦ EvalDistEq.bind_right _ fun Q ↦ ?_
  have h_enc : ∀ i, Enc_C mask (Q i) =
      Enc_C (mask + (f, rnd) <• (γ : R)) (Q i) - y (Q i) <• (γ : R) := by
    intro i
    rw [h_y, map_add, map_smul]
    simp
  have h_claim : ⟪sl st 0, mask.1⟫ =
      ⟪sl st 0, (mask + (f, rnd) <• (γ : R)).1⟫ - μ <• (γ : R) := by
    change _ = ⟪sl st 0, mask.1 + f <• (γ : R)⟫ - _
    rw [innerProd_add_smul, h_μ, add_sub_cancel_right]
  simp only [h_enc, h_claim]
  exact Eq.subst (motive := fun z ↦ _ =ᵈ z) rfl EvalDistEq.rfl

omit [SampleableType ι] [SampleableType Ch] in
/-- The log of the verifier of the base case: its queries to the input word at the spot-check
positions, then its queries to the mask word at the same positions. -/
theorem verifierLog_baseCase (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (x : M × St)
    (y : ι → «Σ») (g : ι → «Σ») (μt : M) (γ : Ch) (ans : (Fin ℓ → R) × (Fin r → R))
    (Q : Fin t → ι) :
    verifierLog (baseCase (Ch := Ch) (t := t) Enc_C sl) x y
      (⟨g, ⟨μt, ⟨γ, ⟨ans, ⟨Q, PUnit.unit⟩⟩⟩⟩⟩ :
        OracleTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t)) =
      ((List.finRange t).flatMap fun i ↦ [⟨.inl (Q i), y (Q i)⟩]) ++
        ((List.finRange t).flatMap fun i ↦ [⟨.inr (.inl (Q i)), g (Q i)⟩]) := by
  rw [verifierLog_eq_traceOn]
  simp only [baseCase, withInputOracles, toPublic, Public.compile]
  refine (VerifierComp.traceOn_mapBundle _ _ _ _).trans ?_
  simp only [VerifierComp.traceOn_monadBind, VerifierComp.traceOn_ofFn_query,
    VerifierComp.eval_ofFn_query_fst, List.all_nil, ↓reduceIte,
    VerifierComp.traceOn_check, List.nil_append]
  simp only [OracleMap.comp, OracleMap.weaken, OracleMap.pair, OracleMap.fst, OracleMap.snd,
    OracleMap.id, PrefixOf.map, QueryImpl.apply_compose, simulateQ_query, simulateQ_map,
    loggedRun_map, loggedRun_query, OracleQuery.input_query, OracleQuery.cont_query]
  split_ifs <;> exact congrArg₂ (· ++ ·) rfl (List.append_nil _)

/-- The view of the verifier of the base case, from what is observed: the transcript without the
mask word, and the log of its queries: the input word at the spot-check positions, then the mask
word at the same positions. -/
def baseDecode :
    Decoder (M × St) ι «Σ» (baseProtocolSpec R M «Σ» ι Ch ℓ r t) (BaseView R M «Σ» Ch ℓ r t) t :=
  fun _ v Q ys ↦
    ⟨(⟨PUnit.unit, ⟨v.2.2.1, ⟨v.1, ⟨v.2.2.2, ⟨Q, PUnit.unit⟩⟩⟩⟩⟩ :
        ViewTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t)),
      ((List.finRange t).flatMap fun i ↦ [⟨.inl (Q i), ys i⟩]) ++
        ((List.finRange t).flatMap fun i ↦ [⟨.inr (.inl (Q i)), v.2.1 i⟩])⟩

omit [SampleableType ι] [SampleableType Ch] in
/-- The observation of the base case is faithful: it determines the view of the verifier and the
log of its queries. -/
theorem baseObservation_isFaithful (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) :
    (baseObservation (R := R) (M := M) («Σ» := «Σ») (ι := ι) (St := St) (Ch := Ch) (ℓ := ℓ)
      (r := r) (t := t)).IsFaithful (baseCase (Ch := Ch) (t := t) Enc_C sl) baseDecode := by
  rintro x y ⟨g, ⟨μt, ⟨γ, ⟨ans, ⟨Q, ⟨⟩⟩⟩⟩⟩⟩
  exact congrArg (Sigma.mk _) (verifierLog_baseCase Enc_C sl x y g μt γ ans Q)

/-- A distinguisher that makes no query. -/
def noDistinguisher : UniformQuery Unit Unit Unit 0 Unit Unit where
  init _ := pure ()
  decide _ _ _ := pure ()

/-- **Zero knowledge of the base case, for the view of its verifier.** On every input of
`R_{C,sl}`, the view of the honest verifier of the script `baseCase`, with the log of its queries,
has the distribution of the output of the decoded simulator, which makes `t` uniform queries to
the input word. -/
theorem baseCase_viewHVZK
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St))
    (μ : M) (st : St) (y : ι → «Σ») (f : Fin ℓ → R) (rnd : Fin r → R)
    (h : R_C_sl Enc_C sl μ st y f rnd) :
    ViewHVZKOn (baseCase (Ch := Ch) (t := t) Enc_C sl)
      ((baseSimulator Enc_C sl noDistinguisher).decoded id baseDecode) (μ, st)
      (pure (y, (f, rnd))) 0 :=
  ViewHVZKOn.of_hvzk (baseObservation_isFaithful Enc_C sl)
    (baseCase_hvzk Enc_C sl noDistinguisher μ st y f rnd h)

end Zook
