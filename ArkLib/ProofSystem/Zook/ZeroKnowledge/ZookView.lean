/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptProtocol
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.StageReads

/-! # ZOOK: zero knowledge for the view of the verifier

`zook_hvzk` in `ZeroKnowledge/ScriptProtocol.lean` is zero knowledge of the honest run of the
script `zook` as `zookObservation` observes it. This file shows that this observation determines
the view of the verifier that the framework compiles from the script: the transcript without the
oracle messages, and the log of its queries to the input word and to the oracle messages
(`zookObservation_isFaithful`). Zero knowledge for that view follows (`zook_viewHVZK`).

The verifier of ZOOK reads the input word of each stage at the positions of its code switch, and
the last word and the mask word of the base case at the spot-check positions
(`covered_zook`). The observation records these positions with the values there. The decoder
`zookDecode` builds a fake run from them and returns the view of the verifier on it.

The positions of the words have decidable equality, which the fake words need.

## Main definitions

* `zookAgree`: the agreement between two runs that covers the reads of the verifier of ZOOK.
* `zookFake`: the fake run of ZOOK from what is observed.
* `zookDecode`: the view of the verifier from what is observed.

## Main statements

* `traceOn_baseCase`, `covered_baseCase`: the reads of the verifier of the base case.
* `covered_zook`: the reads of the verifier of ZOOK.
* `zookObservation_isFaithful`: the observation of ZOOK determines the view of the verifier.
* `zook_viewHVZK`: the script `zook` is honest-verifier zero-knowledge for the view of its
  verifier.

## Correspondence with [CFW26]

* `zook_viewHVZK`: the zero-knowledge part of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec
open scoped RightActions

section BaseLog

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [SampleableType R]
  {ℓ r t : ℕ} {Ch : Set R} {FullB : OracleBundle}

/-- The queries of the verifier of the base case, inside any bundle of oracles: the queries that
the route to the input word makes for the spot-check positions, then those that the map to the
oracle messages makes for the mask word at the same positions. -/
theorem traceOn_baseCase (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (x : M × St)
    (tr : OracleTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t))
    (route : OracleMap FullB (OracleSlot.word ι «Σ»).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle (baseProtocolSpec R M «Σ» ι Ch ℓ r t)
      (toView _ tr).path)) (D : FullB.Data) :
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
      ((baseCase (Ch := Ch) (t := t) Enc_C sl x).toPublic.compile (toView _ tr) route msgs) =
      ((List.finRange t).flatMap fun i ↦
        (loggedRun (FullB.answer D) (route.impl (tr.2.2.2.2.1 i))).2) ++
      ((List.finRange t).flatMap fun i ↦
        (loggedRun (FullB.answer D) (msgs.impl (Sum.inl (tr.2.2.2.2.1 i)))).2) := by
  obtain ⟨μ, st⟩ := x
  obtain ⟨g, ⟨μt, ⟨γ, ⟨ans, ⟨Q, ⟨⟩⟩⟩⟩⟩⟩ := tr
  simp only [baseCase, withInputOracles, toPublic, Public.compile]
  refine (VerifierComp.traceOn_mapBundle _ _ _ _).trans ?_
  simp only [VerifierComp.traceOn_monadBind, VerifierComp.traceOn_ofFn_query,
    VerifierComp.eval_ofFn_query_fst, List.all_nil, ↓reduceIte,
    VerifierComp.traceOn_check, List.nil_append, OracleMap.comp_id]
  simp only [OracleMap.comp, OracleMap.weaken, OracleMap.pair, OracleMap.fst, OracleMap.snd,
    OracleMap.id, PrefixOf.map, QueryImpl.apply_compose, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map]
  split_ifs <;> exact congrArg₂ (· ++ ·) rfl (List.append_nil _)

/-- The agreement that the base case needs: on the input word and on the mask word, at the
spot-check positions. -/
def baseAgree (y y' : ι → «Σ») (tr tr' : OracleTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t)) :
    Prop :=
  (∀ i, y' (tr.2.2.2.2.1 i) = y (tr.2.2.2.2.1 i)) ∧
    ∀ i, tr'.1 (tr.2.2.2.2.1 i) = tr.1 (tr.2.2.2.2.1 i)

/-- `baseAgree` covers the reads of the verifier of the base case. -/
theorem covered_baseCase (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) :
    Covered (baseCase (Ch := Ch) (t := t) Enc_C sl) baseAgree := by
  intro FullB x tr tr' route msgs D D' h_route h_msgs h_D h_D' h_RA e h_e
  rw [traceOn_baseCase, List.mem_append] at h_e
  rcases h_e with h_e | h_e
  · obtain ⟨i, -, h_i⟩ := List.mem_flatMap.mp h_e
    exact h_route.coveredAt (q := tr.2.2.2.2.1 i) (h_RA.1 i) e h_i
  · obtain ⟨i, -, h_i⟩ := List.mem_flatMap.mp h_e
    refine h_msgs.coveredAt (q := Sum.inl (tr.2.2.2.2.1 i)) ?_ e h_i
    obtain ⟨g, ⟨μt, ⟨γ, ⟨ans, ⟨Q, ⟨⟩⟩⟩⟩⟩⟩ := tr
    obtain ⟨g', ⟨μt', ⟨γ', ⟨ans', ⟨Q', ⟨⟩⟩⟩⟩⟩⟩ := tr'
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.mp h_D
    obtain ⟨-, h₂'⟩ := Sigma.mk.inj_iff.mp h_D'
    have h_g : (msgs.f D).1 = g := congrArg Prod.fst (eq_of_heq h₂)
    have h_g' : (msgs.f D').1 = g' := congrArg Prod.fst (eq_of_heq h₂')
    change (msgs.f D').1 (Q i) = (msgs.f D).1 (Q i)
    rw [h_g, h_g']
    exact h_RA.2 i

end BaseLog

section ZookLog

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ} [SampleableType R]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] [SampleableType R] in
/-- `toBase` makes no query, and its output word is its input word. -/
theorem passes_toBase {«Σ» ι St : Type} {K ℓ a r : ℕ} :
    Passes (toBase (R := R) (ι := ι) («Σ» := «Σ») (M := M) (St := St) (K := K) (ℓ := ℓ)
      (a := a) (dₘ := dₘ) (dₛ := dₛ) (r := r)) := by
  intro FullB x tr route msgs D
  refine ⟨?_, ?_⟩
  · simp only [toBase, withInputOracles, toPublic, Public.compile]
    rfl
  · simp only [toBase, withInputOracles, toPublic, Public.leafRoute]
    refine OracleMap.ext' rfl fun q ↦ ?_
    change simulateQ route.impl (simulateQ _ (liftM _)) = _
    simp [PrefixOf.map, OracleMap.id]

/-- The agreement that the verifier of ZOOK needs between two runs: at each stage, the input
words agree at the positions of the code switch, and at the base case the input words and the
mask words agree at the spot-check positions. -/
def zookAgree (N : ℕ) :
    (ι 0 → BHypercube (K 0) → Fin w → M) → (ι 0 → BHypercube (K 0) → Fin w → M) →
    OracleTranscript (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N) →
    OracleTranscript (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N) → Prop :=
  loopAgree (ιL := ι) (AL := fun i ↦ BHypercube (K i) → Fin w → M)
    (q := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    (fun _ tr ↦ List.ofFn (stageSwitchTranscript tr).2.2.2.1.1)
    (fun _ tr ↦ (stageSwitchTranscript tr).1) N
    (fun y y' tr tr' ↦ baseAgree (R := R) (M := M) (Ch := Ch)
      (ℓ := 2 ^ K N * ℓ N + 2 ^ K N * a N) (r := 2 ^ K N * (p dₘ dₛ + r N)) (t := t N) y y'
      (Generic.Transcript.split OracleProtocolSpec.done (fun _ ↦ _) tr).2
      (Generic.Transcript.split OracleProtocolSpec.done (fun _ ↦ _) tr').2)

/-- **The reads of the verifier of ZOOK.** `zookAgree` covers the reads of the verifier that the
framework compiles from the script `zook`. -/
theorem covered_zook (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    Covered (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)
      (zookAgree (R := R) (M := M) (Ch := Ch) (ι := ι) (Dood := Dood) (Dze := Dze) (K := K) (ℓ := ℓ)
        (a := a) (r := r) (dₘ := dₘ) (dₛ := dₛ) (w := w) (t := t) (tood := tood) N) :=
  Covered.repeatUp (ιL := ι) (AL := fun i ↦ BHypercube (K i) → Fin w → M)
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (W := fun i ↦ MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i))
    (q := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    (fun _ tr ↦ List.ofFn (stageSwitchTranscript tr).2.2.2.1.1)
    (fun _ tr ↦ (stageSwitchTranscript tr).1) N
    (fun i x ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_dim i) (zeood i) (ze i) x)
    (fun x ↦ (toBase x).bind fun y ↦
      baseCase (Enc_C_flatₗ (Enc N)) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    _ (fun i ↦ readsAt_stage m _ _ (Enc (i + 1)) (h_dim i) (zeood i) (ze i))
    (fun i ↦ outMsg_stage m _ _ (Enc (i + 1)) (h_dim i) (zeood i) (ze i))
    (Covered.bind_passes passes_toBase (covered_baseCase _ _))

end ZookLog

section BaseFake

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [SampleableType R] [DecidableEq ι]
  {ℓ r t : ℕ} {Ch : Set R}

/-- The fake run of the base case, from its view, the spot-check positions and the answers of the
input word: the input word and the mask word have the recorded values at these positions. -/
def baseFake (v : BaseView R M «Σ» Ch ℓ r t) (Q : Fin t → ι) (ans : Fin t → «Σ») :
    (ι → «Σ») × OracleTranscript (baseProtocolSpec R M «Σ» ι Ch ℓ r t) :=
  (wordOf 0 Q ans, ⟨wordOf 0 Q v.2.1, ⟨v.2.2.1, ⟨v.1, ⟨v.2.2.2, ⟨Q, PUnit.unit⟩⟩⟩⟩⟩)

omit [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] [Module Rᵐᵒᵖ «Σ»]
  [DecidableEq «Σ»] [SampleableType R] in
/-- The fake run of the base case agrees with the real run where the verifier reads. -/
theorem fakeAgrees_baseCase :
    FakeAgrees (X := M × St) (baseObservation (R := R) (M := M) («Σ» := «Σ») (ι := ι) (Ch := Ch)
      (ℓ := ℓ) (r := r) (t := t)) baseFake baseAgree := by
  rintro x y ⟨g, ⟨μt, ⟨γ, ⟨ans, ⟨Q, ⟨⟩⟩⟩⟩⟩⟩
  refine ⟨rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact wordOf_apply 0 Q y i
  · exact wordOf_apply 0 Q g i

end BaseFake

section ZookFaithful

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ d w td : ℕ} {S O : Type}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [SampleableType Ch] [SampleableType R] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
  [∀ i, SampleableType (Rows R (K i) (r i))] [∀ i, DecidableEq (ι i)]

/-- The fake run of ZOOK, from what `zookObservation` observes: the fake runs of the stages and of
the base case, joined by `loopFake`. -/
def zookFake (N : ℕ) :
    LoopView ι (fun i ↦ BHypercube (K i) → Fin w → M)
      (ZookStageView M Ch ι Dood Dze K tood t d w) (fun _ ↦ 0) N
      (BaseView R M (BHypercube (K N) → Fin w → M) Ch (2 ^ K N * ℓ N + 2 ^ K N * a N)
        (2 ^ K N * (p dₘ (d + 2) + r N)) (t N)) (t N) →
    (Fin (loopQueries (fun _ ↦ 0) N (t N)) → ι 0) →
    (Fin (loopQueries (fun _ ↦ 0) N (t N)) → BHypercube (K 0) → Fin w → M) →
    (ι 0 → BHypercube (K 0) → Fin w → M) ×
      OracleTranscript (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N) :=
  loopFake (ιL := ι) (AL := fun i ↦ BHypercube (K i) → Fin w → M)
    (VL := ZookStageView M Ch ι Dood Dze K tood t d w) (bL := fun _ ↦ 0)
    (q := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) (d + 2) (t i) (tood i))
    (fun i ↦ stageFake (K' := K (i + 1))) N baseFake

omit [SampleableType Ch] [∀ i, SampleableType (ι i)] [∀ i, SampleableType (Dood i)]
  [∀ i, SampleableType (Dze i)] [∀ i, SampleableType (Rows R (K i) (r i))] in
/-- The fake run of ZOOK agrees with the real run where the verifier reads. -/
theorem zook_fakeAgrees (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    FakeAgrees (zookObservation N m Enc h_dim zeood ze S₀) (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ)
      (a := a) (r := r) N)
      (zookAgree (R := R) (M := M) (Ch := Ch) (ι := ι) (Dood := Dood) (Dze := Dze) (K := K) (ℓ := ℓ)
        (a := a) (r := r) (dₘ := dₘ) (dₛ := d + 2) (w := w) (t := t) (tood := tood) N) :=
  FakeAgrees.repeatUp (ιL := ι) (AL := fun i ↦ BHypercube (K i) → Fin w → M)
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (Msg := fun i ↦ Fin (2 ^ K i * ℓ i + 2 ^ K i * a i) → R)
    (Rn := fun i ↦ Fin ((K i + 1) * p dₘ (d + 2) + 2 ^ K i * r i) → R)
    (q := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) (d + 2) (t i) (tood i))
    (fun _ ↦ stageObservation) (fun i ↦ stageFake (K' := K (i + 1)))
    (fun _ tr ↦ List.ofFn (stageSwitchTranscript tr).2.2.2.1.1)
    (fun _ tr ↦ (stageSwitchTranscript tr).1)
    (fun i ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_dim i)
      (zeood i) (ze i)) N
    (baseObservation (R := R) (M := M) («Σ» := BHypercube (K N) → Fin w → M) (Ch := Ch)
      (ℓ := 2 ^ K N * ℓ N + 2 ^ K N * a N) (r := 2 ^ K N * (p dₘ (d + 2) + r N)) (t := t N))
    baseFake _
    (fun i _ ↦ roundAgrees_stage m _ _ (Enc (i + 1)) (h_dim i) (zeood i) (ze i))
    (fun x y tr ↦ fakeAgrees_baseCase x y tr)

/-- The view of the verifier of ZOOK from what is observed: the view of the script's verifier,
with the log of its queries, on the fake run. -/
def zookDecode (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    Decoder (M × St₀) (ι 0) (BHypercube (K 0) → Fin w → M)
      (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N)
      (LoopView ι (fun i ↦ BHypercube (K i) → Fin w → M)
        (ZookStageView M Ch ι Dood Dze K tood t d w) (fun _ ↦ 0) N
        (BaseView R M (BHypercube (K N) → Fin w → M) Ch (2 ^ K N * ℓ N + 2 ^ K N * a N)
          (2 ^ K N * (p dₘ (d + 2) + r N)) (t N)) (t N))
      (loopQueries (fun _ ↦ 0) N (t N)) :=
  fun x v Q ans ↦
    ⟨toView _ (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ) (a := a) (r := r) N v Q ans).2,
      verifierLog (zook (Ch := Ch) N m Enc h_dim zeood ze S₀) x
        (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ) (a := a) (r := r) N v Q ans).1
        (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ) (a := a) (r := r) N v Q ans).2⟩

omit [SampleableType Ch] [∀ i, SampleableType (ι i)] [∀ i, SampleableType (Dood i)]
  [∀ i, SampleableType (Dze i)] [∀ i, SampleableType (Rows R (K i) (r i))] in
/-- **The observation of ZOOK is faithful.** The view of the verifier that the framework compiles
from the script `zook`, with the log of its queries to the input word and to the oracle messages,
is `zookDecode` of what `zookObservation` records. -/
theorem zookObservation_isFaithful (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    (zookObservation N m Enc h_dim zeood ze S₀).IsFaithful
      (zook (Ch := Ch) N m Enc h_dim zeood ze S₀) (zookDecode N m Enc h_dim zeood ze S₀) :=
  Observation.isFaithful_of_covered (covered_zook N m Enc h_dim zeood ze S₀)
    (zookObservation N m Enc h_dim zeood ze S₀)
    (fun _ v Q ans ↦ (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ) (a := a) (r := r) N v Q ans).1)
    (fun _ v Q ans ↦ (zookFake (R := R) (dₘ := dₘ) (ℓ := ℓ) (a := a) (r := r) N v Q ans).2)
    (fun x y tr ↦ (zook_fakeAgrees N m Enc h_dim zeood ze S₀ x y tr).1)
    (fun x y tr ↦ (zook_fakeAgrees N m Enc h_dim zeood ze S₀ x y tr).2)

/-- **Zero knowledge of ZOOK, for the view of its verifier.** Under the hypotheses of `zook_hvzk`,
on every true claim with the randomness of the input word drawn fresh, the view of the honest
verifier of the script `zook` is at distance at most `zookZKError K ζ ζze N` from the output of a
simulator that makes `t 0` uniform queries to the input word. The view is that of
`Choreo.honestView`: the transcript without the oracle messages, and the log of the queries of
the verifier that the framework compiles from the script. The simulator is `zookSimulator`
followed by `zookDecode`. -/
theorem zook_viewHVZK
    (N : ℕ) (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (m : Fin dₘ → M) (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i < N, ∀ ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M)) (ζ : ℕ → ℝ)
    (h_zk : ∀ i < N, IsZKEncoding
      (fun x : (Fin (ℓ i + a i + p dₘ (d + 2)) → R) × (Fin (r i) → R) ↦ Enc i (plusMessage x))
      (t i) (simC i) (ζ i))
    (h_zk_base : IsZKEncoding (maskedEnc (k := K N) (Enc N)) (t N) (rowsSim (k := K N) (simC N))
      (2 ^ K N * ζ N))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) (ζze : ℕ → ℝ)
    (h_ze : ∀ i < N, IsPrivateZeroEvader (R := R) (n := ℓ i + a i + p dₘ (d + 2) + r i)
      (zeood i) (simze i) (ζze i))
    (x : M × St₀) (f : Fin (2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0) → R) (h_x : ⟪S₀ x.2 0, f⟫ = x.1) :
    ViewHVZKOn (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)
      ((zookSimulator N m Enc h_dim zeood ze S₀ simC simze noDistinguisher).decoded
        (loopSel (nq := t) (b := fun _ ↦ 0) (fun _ ↦ Fin.elim0) N id)
        (zookDecode N m Enc h_dim zeood ze S₀)) x
      (freshInput (Function.uncurry (Enc_C_flat' (k := K 0) (Enc 0))) f)
      (zookZKError K ζ ζze N) :=
  ViewHVZKOn.of_hvzk (zookObservation_isFaithful N m Enc h_dim zeood ze S₀)
    (zook_hvzk N h_Ch h_d m h_m Enc h_dim zeood ze h_central_ze S₀ simC ζ h_zk h_zk_base simze ζze
      h_ze noDistinguisher x f h_x)

end ZookFaithful

end Zook
