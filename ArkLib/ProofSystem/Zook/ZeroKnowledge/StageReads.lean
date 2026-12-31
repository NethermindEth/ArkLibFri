/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.UniformQueryZK.Fake
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptStage

/-! # ZOOK: what the verifier of a stage reads

The verifier that the framework compiles from the script `stage` makes `t` queries: those of the
code switch to the folded word, each of which is one query to the input word of the stage at the
same position. The output word of a stage is its oracle message, the new word.

This file proves these two facts in the form of `Interactive/Security/UniformQueryZK/Reads.lean`
(`readsAt_stage`, `outMsg_stage`), from the parts of the script, and gives the fake run of a stage
that `Interactive/Security/UniformQueryZK/Fake.lean` needs.

## Main definitions

* `stageSwitchTranscript`: the code-switch part of the transcript of a stage.
* `stageFake`: the fake run of a stage.

## Main statements

* `traceOn_codeSwitch`, `leafRoute_codeSwitch`: the queries and the output route of the verifier
  of the code switch.
* `relay_maskRound`, `relay_sumcheckRound`, `relay_foldOutput`, `relay_toSwitch`: the other parts
  of a stage make no query.
* `readsAt_stage`, `outMsg_stage`: the reads and the output word of the verifier of a stage.
* `roundAgrees_stage`: the fake run of a stage agrees with the real run where the verifier reads.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec
open scoped RightActions

section CodeSwitchLog

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [SampleableType R] {ℓ r rood r' w t tood : ℕ} {FullB : OracleBundle}

/-- The queries of the verifier of the code switch, inside any bundle of oracles: the queries that
the route to the input word makes for the `t` positions of the transcript. -/
theorem traceOn_codeSwitch (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') (x : M × St)
    (tr : OracleTranscript (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood))
    (route : OracleMap FullB (OracleSlot.word ι (Fin w → M)).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle
      (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood) (toView _ tr).path))
    (D : FullB.Data) :
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
      ((codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next x).toPublic.compile
        (toView _ tr) route msgs) =
      (List.finRange t).flatMap fun i ↦
        (loggedRun (FullB.answer D) (route.impl (tr.2.2.2.1.1 i))).2 := by
  obtain ⟨μ, st⟩ := x
  obtain ⟨g, ⟨ρood, ⟨ys, ⟨c, ⟨⟩⟩⟩⟩⟩ := tr
  simp only [codeSwitch, withInputOracles, toPublic, Public.compile]
  refine (VerifierComp.traceOn_mapBundle _ _ _ _).trans ?_
  simp only [VerifierComp.traceOn_monadBind, VerifierComp.traceOn_ofFn_query,
    VerifierComp.eval_ofFn_query_fst, List.all_nil, ↓reduceIte, OracleMap.comp_id]
  simp only [OracleMap.comp, OracleMap.weaken, OracleMap.pair, OracleMap.fst, OracleMap.id,
    PrefixOf.map, QueryImpl.apply_compose, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map]
  exact List.append_nil _

/-- The route to the output word of the code switch is the route to its oracle message, the new
word. -/
theorem leafRoute_codeSwitch (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') (x : M × St)
    (tr : OracleTranscript (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood))
    (route : OracleMap FullB (OracleSlot.word ι (Fin w → M)).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle
      (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood) (toView _ tr).path))
    (D : FullB.Data) :
    (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next x).toPublic.leafRoute
        (toView _ tr) route msgs D =
      (OracleMap.fst _ _).comp msgs := by
  obtain ⟨μ, st⟩ := x
  obtain ⟨g, ⟨ρood, ⟨ys, ⟨c, ⟨⟩⟩⟩⟩⟩ := tr
  simp only [codeSwitch, withInputOracles, toPublic, Public.leafRoute]
  exact OracleMap.snd_comp_pair route _

/-- The verifier of the code switch reads its input word at the queried positions. -/
theorem readsAt_codeSwitch (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') :
    ReadsAt (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next)
      (fun tr ↦ List.ofFn tr.2.2.2.1.1) := by
  intro FullB x tr route msgs D e h_e
  rw [traceOn_codeSwitch] at h_e
  obtain ⟨i, -, h_i⟩ := List.mem_flatMap.mp h_e
  exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, h_i⟩

/-- The output word of the code switch is its oracle message. -/
theorem outMsg_codeSwitch (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') :
    OutMsg (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next) (fun tr ↦ tr.1) := by
  intro FullB x tr route msgs D
  rw [leafRoute_codeSwitch]
  refine ⟨fun h ↦ (OracleMap.isLift_fst _ _).comp h, fun D'' tr' h_m ↦ ?_⟩
  obtain ⟨g, ⟨ρood, ⟨ys, ⟨c, ⟨⟩⟩⟩⟩⟩ := tr
  obtain ⟨g', ⟨ρood', ⟨ys', ⟨c', ⟨⟩⟩⟩⟩⟩ := tr'
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.mp h_m
  exact congrArg Prod.fst (eq_of_heq h₂)

end CodeSwitchLog

section Leaves

variable {R M ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {K ℓ a dₘ dₛ r w : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- The mask round is a relay: its verifier makes no query, and its output word is its input
word. -/
theorem relay_maskRound (m : Fin dₘ → M) :
    Relay (maskRound (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
      (dₛ := dₛ) (r := r) (St := St) m) := by
  intro FullB x tr route msgs D
  obtain ⟨μ, st⟩ := x
  obtain ⟨μt, ⟨ε, ⟨⟩⟩⟩ := tr
  refine ⟨?_, fun z ↦ ?_⟩
  · simp only [maskRound, withInputOracles, toPublic, Public.compile]
    rfl
  · refine congrArg (fun oa ↦ (loggedRun (FullB.answer D) oa).2) ?_
    change simulateQ route.impl (simulateQ _ (liftM _)) = _
    simp [PrefixOf.map, OracleMap.id]

/-- A sumcheck round is a relay: its verifier makes a check and no query. -/
theorem relay_sumcheckRound (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (j : ℕ) :
    Relay (sumcheckRound (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (dₛ := dₛ) (r := r)
      m sl slₐ j) := by
  intro FullB x tr route msgs D
  obtain ⟨⟨μ, st, ε⟩, γ⟩ := x
  obtain ⟨h, ⟨g, ⟨⟩⟩⟩ := tr
  refine ⟨?_, fun z ↦ ?_⟩
  · simp only [sumcheckRound, withInputOracles, toPublic, Public.compile]
    change VerifierComp.traceOn _ _ (VerifierComp.checkThen _ (decide _) _) = []
    simp only [VerifierComp.traceOn]
    split_ifs <;> rfl
  · refine congrArg (fun oa ↦ (loggedRun (FullB.answer D) oa).2) ?_
    change simulateQ route.impl (simulateQ _ (liftM _)) = _
    simp [PrefixOf.map, OracleMap.id]

omit [DecidableEq M] in
/-- `foldOutput` is a relay: a query to the folded word is one query to the input word at the same
position. -/
theorem relay_foldOutput (m : Fin dₘ → M) :
    Relay (foldOutput (ι := ι) («Σ» := Fin w → M) (R := R) (Ch := Ch) (k := K) (ℓ := ℓ) (a := a)
      (dₛ := dₛ) (r := r) (St := St) m) := by
  intro FullB x tr route msgs D
  obtain ⟨⟨μ, st, ε⟩, γ⟩ := x
  refine ⟨?_, fun z ↦ ?_⟩
  · simp only [foldOutput, withInputOracles, toPublic, Public.compile]
    rfl
  · simp only [foldOutput, withInputOracles, toPublic, Public.leafRoute]
    simp [OracleMap.comp, OracleMap.weaken, PrefixOf.map, OracleMap.id, foldMap, loggedRun_map]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] in
/-- `toSwitch` is a relay: a query to the word with one row is a query at the same position. -/
theorem relay_toSwitch :
    Relay (toSwitch (ι := ι) (w := w) (M := M) (St := St) (R := R) (Ch := Ch) (K := K)
      (dₘ := dₘ) (ℓ := ℓ) (a := a) (dₛ := dₛ) (r := r)) := by
  intro FullB x tr route msgs D
  refine ⟨?_, fun z ↦ ?_⟩
  · simp only [toSwitch, withInputOracles, toPublic, Public.compile]
    rfl
  · simp only [toSwitch, withInputOracles, toPublic, Public.leafRoute]
    simp [OracleMap.comp, OracleMap.weaken, PrefixOf.map, OracleMap.id, unitRowsMap,
      loggedRun_map]

end Leaves

section StageLog

variable {R M ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {«Σ₂» : Type}
  {K ℓ a r K' ℓ' a' r' dₘ dₛ rood w t tood : ℕ} {Ch : Set R} [SampleableType R]

/-- The code-switch part of the transcript of a stage. -/
def stageSwitchTranscript
    (tr : OracleTranscript (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' dₛ t tood)) :
    OracleTranscript (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood) :=
  (repeatSplit (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) K
    (Generic.Transcript.split (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr).2).2

/-- The verifier of a stage reads its input word at the positions of the code switch. -/
theorem readsAt_stage (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    ReadsAt (stage (Ch := Ch) (ι := ι) m sl slₐ Enc_C₂ h_dim zeood ze)
      (fun tr ↦ List.ofFn (stageSwitchTranscript tr).2.2.2.1.1) :=
  ReadsAt.bind (relay_maskRound m)
    (ReadsAt.repeatUp (T := fun j ↦ RoundStatement M St Ch j)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (q := fun _ ↦ roundProtocolSpec M Ch dₛ) K
      (fun j x ↦ sumcheckRound m sl slₐ j x) _ _ (fun j ↦ relay_sumcheckRound m sl slₐ j)
      (ReadsAt.bind (relay_foldOutput m) (ReadsAt.bind relay_toSwitch
        (readsAt_codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
          (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))))))

/-- The output word of a stage is the new word of its transcript. -/
theorem outMsg_stage (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    OutMsg (stage (Ch := Ch) (ι := ι) m sl slₐ Enc_C₂ h_dim zeood ze)
      (fun tr ↦ (stageSwitchTranscript tr).1) :=
  OutMsg.bind
    (OutMsg.repeatUp (T := fun j ↦ RoundStatement M St Ch j)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (q := fun _ ↦ roundProtocolSpec M Ch dₛ) K
      (fun j x ↦ sumcheckRound m sl slₐ j x) _ _
      (OutMsg.bind (OutMsg.bind
        (outMsg_codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
          (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2))))))

end StageLog

section StageFake

variable {R M ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {«Σ₂» : Type}
  {K ℓ a r K' ℓ' a' r' dₘ d rood w t tood : ℕ} {Ch : Set R} [SampleableType R] [DecidableEq ι]

/-- The fake run of a stage, from the view of the stage and a fake new word `g'`. The input word
has the recorded columns at the positions of the code switch. The transcript has the public
messages of the view and the new word `g'`. -/
def stageFake
    (v : CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M)
      (SwitchView M Dood Dze tood) t)
    (_ : Fin 0 → ι) (_ : Fin 0 → BHypercube K → Fin w → M) (g' : ι' → BHypercube K' → «Σ₂») :
    (ι → BHypercube K → Fin w → M) ×
      OracleTranscript (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood) :=
  (wordOf 0 v.2.1.1 v.2.1.2,
    Generic.Transcript.append (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood))
      ⟨v.1.1, ⟨v.1.2.1, PUnit.unit⟩⟩
      (repeatJoin (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        (fun i ↦ ⟨v.1.2.2.2 i, ⟨v.1.2.2.1 i, PUnit.unit⟩⟩)
        ⟨g', ⟨v.2.2.1, ⟨v.2.2.2.1, ⟨(v.2.1.1, v.2.2.2.2), PUnit.unit⟩⟩⟩⟩))

/-- The fake run of a stage agrees with the real run: it has the same view, its input word
agrees with the real one at the positions of the code switch, and its new word is the given
one. -/
theorem roundAgrees_stage (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    RoundAgrees (stage (Ch := Ch) (ι := ι) m sl slₐ Enc_C₂ h_dim zeood ze) stageObservation
      (stageFake (K' := K'))
      (fun tr ↦ List.ofFn (stageSwitchTranscript tr).2.2.2.1.1)
      (fun tr ↦ (stageSwitchTranscript tr).1) := by
  intro x y tr g'
  have h_snd := evalClaim_stage_snd m sl slₐ Enc_C₂ h_dim zeood ze x y tr
  refine ⟨?_, ?_, ?_, h_snd.symm, h_snd⟩
  · have h_tr := Generic.Transcript.append_split (maskProtocolSpec M Ch)
      (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr
    have h_rs := repeatJoin_repeatSplit (m := .oracle)
      (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
      (Generic.Transcript.split (maskProtocolSpec M Ch)
        (fun _ ↦ Choreo.repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch (d + 2)) K
          (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) tr).2
    conv_lhs => rw [← h_tr, ← h_rs]
    exact toView_append_congr rfl (toView_repeatJoin_congr K _ _ _ _ (fun _ ↦ rfl) rfl)
  · intro z h_z
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h_z
    exact wordOf_apply 0 _ y i
  · simp only [stageFake, stageSwitchTranscript, Generic.Transcript.split_append,
      repeatSplit_repeatJoin]

end StageFake

end Zook
