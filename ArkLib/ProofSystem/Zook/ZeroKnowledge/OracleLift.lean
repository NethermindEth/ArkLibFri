/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.VerifierView

/-! # Oracle maps that answer a query by one query

A compiled verifier reaches the input oracles and the oracle messages through oracle maps: the
projections of the bundle of all oracles, and the maps that split the oracle messages of an
appended protocol. Each of these answers a query by one query to its input bundle. This file names
that property (`OracleMap.IsLift`) and shows that these maps have it.

For a lift, the answer to a query determines the answer to the query that the lift makes. So if
two oracle data give the same answer through a lift, the queries that the lift logs on the one are
answered in the same way by the other (`OracleMap.IsLift.coveredAt`).

This file is not specific to ZOOK. It is here until the interaction layer has a place for it.

## Main definitions

* `OracleMap.IsLift`: an oracle map that answers each query by one query, read through an
  injective function.
* `OracleMap.CoveredAt`: one oracle datum answers the queries that a map makes on another as the
  other does.

## Main statements

* `OracleMap.IsLift.coveredAt`: for a lift, agreement on the answers gives agreement on the
  queries.
* `OracleMap.CoveredAt.comp`: coverage of a composition.
* `OracleMap.IsLift.comp`, `OracleMap.IsLift.pair`, `OracleMap.IsLift.par`: lifts are closed under
  composition, pairing and sums.
* `isLift_splitOracleMessages`: splitting the oracle messages of an appended protocol is a lift.
-/

@[expose] public section

namespace Interactive

open Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens

namespace OracleMap

variable {In Mid Out Other B : OracleBundle}

/-- An oracle map is a lift if it answers each query by one query to its input bundle, read
through an injective function. The projections and regroupings of sum bundles are lifts. -/
def IsLift (r : OracleMap In Out) : Prop :=
  ∀ q : Out.Query, ∃ (t : In.Query) (conv : In.spec.Range t → Out.spec.Range q),
    Function.Injective conv ∧ r.impl q = conv <$> (liftM (In.spec.query t) : OracleComp In.spec _)

/-- The data `D'` answers the queries that `r` makes for the query `q` on the data `D` as `D`
does. -/
def CoveredAt (r : OracleMap In Out) (D D' : In.Data) (q : Out.Query) : Prop :=
  ∀ e ∈ (loggedRun (In.answer D) (r.impl q)).2, In.answer D' e.1 = e.2

/-- For a lift, agreement on the answer to `q` gives agreement on the query that the lift makes
for `q`. -/
theorem IsLift.coveredAt {r : OracleMap In Out} (h : r.IsLift) {D D' : In.Data} {q : Out.Query}
    (h_q : Out.answer (r.f D') q = Out.answer (r.f D) q) : r.CoveredAt D D' q := by
  obtain ⟨t, conv, h_inj, h_impl⟩ := h q
  have l := r.law D q
  have l' := r.law D' q
  rw [h_impl] at l l'
  simp only [simulateQ_map, simulateQ_query] at l l'
  intro e h_e
  rw [h_impl, loggedRun_map, loggedRun_query] at h_e
  simp only [List.mem_singleton] at h_e
  subst h_e
  exact h_inj (l'.trans (h_q.trans l.symm))

/-- A composition is covered at `q` if the inner map is covered at every query that the outer map
makes for `q`. -/
theorem CoveredAt.comp {h : OracleMap Mid Out} {r : OracleMap In Mid} {D D' : In.Data}
    {q : Out.Query}
    (h_r : ∀ e ∈ (loggedRun (Mid.answer (r.f D)) (h.impl q)).2, r.CoveredAt D D' e.1) :
    (h.comp r).CoveredAt D D' q := by
  intro e h_e
  have h_log := loggedRun_simulateQ (In.answer D) r.impl (Mid.answer (r.f D)) (r.law D) (h.impl q)
  simp only [OracleMap.comp, QueryImpl.apply_compose] at h_e
  rw [h_log] at h_e
  obtain ⟨e₀, h_e₀, h_e⟩ := List.mem_flatMap.mp h_e
  exact h_r e₀ h_e₀ e h_e

/-- The identity is a lift. -/
theorem isLift_id (R : OracleBundle) : (OracleMap.id R).IsLift :=
  fun q ↦ ⟨q, _root_.id, Function.injective_id, (id_map _).symm⟩

/-- The left projection of a sum bundle is a lift. -/
theorem isLift_fst (R R' : OracleBundle) : (OracleMap.fst R R').IsLift :=
  fun q ↦ ⟨.inl q, _root_.id, Function.injective_id, (id_map _).symm⟩

/-- The right projection of a sum bundle is a lift. -/
theorem isLift_snd (R R' : OracleBundle) : (OracleMap.snd R R').IsLift :=
  fun q ↦ ⟨.inr q, _root_.id, Function.injective_id, (id_map _).symm⟩

/-- A composition of lifts is a lift. -/
theorem IsLift.comp {g : OracleMap Mid Out} {h : OracleMap In Mid} (h_g : g.IsLift)
    (h_h : h.IsLift) : (g.comp h).IsLift := by
  intro q
  obtain ⟨t, conv, h_inj, h_impl⟩ := h_g q
  obtain ⟨t', conv', h_inj', h_impl'⟩ := h_h t
  refine ⟨t', conv ∘ conv', h_inj.comp h_inj', ?_⟩
  simp only [OracleMap.comp, QueryImpl.apply_compose, h_impl, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, h_impl', Functor.map_map]
  rfl

/-- The pairing of two lifts is a lift. -/
theorem IsLift.pair {h : OracleMap In Mid} {g : OracleMap In Out} (h_h : h.IsLift)
    (h_g : g.IsLift) : (h.pair g).IsLift := by
  rintro (q | q)
  · exact h_h q
  · exact h_g q

/-- The sum of two lifts is a lift. -/
theorem IsLift.par {h : OracleMap In Mid} {g : OracleMap Out Other} (h_h : h.IsLift)
    (h_g : g.IsLift) : (h.par g).IsLift := by
  rintro (q | q)
  · obtain ⟨t, conv, h_inj, h_impl⟩ := h_h q
    refine ⟨.inl t, conv, h_inj, ?_⟩
    simp only [OracleMap.par, h_impl, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query]
    rfl
  · obtain ⟨t, conv, h_inj, h_impl⟩ := h_g q
    refine ⟨.inr t, conv, h_inj, ?_⟩
    simp only [OracleMap.par, h_impl, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query]
    rfl

/-- Regrouping a sum bundle is a lift. -/
theorem isLift_sumAssocSymm (R₁ R₂ R₃ : OracleBundle) :
    (OracleMap.sumAssocSymm R₁ R₂ R₃).IsLift := by
  rintro ((q | q) | q)
  · exact ⟨.inl q, _root_.id, Function.injective_id, (id_map _).symm⟩
  · exact ⟨.inr (.inl q), _root_.id, Function.injective_id, (id_map _).symm⟩
  · exact ⟨.inr (.inr q), _root_.id, Function.injective_id, (id_map _).symm⟩

/-- Adding the empty bundle on the left is a lift. -/
theorem isLift_emptyLeft (R : OracleBundle) : (OracleMap.emptyLeft R).IsLift := by
  rintro (e | q)
  · exact e.elim
  · exact ⟨q, _root_.id, Function.injective_id, (id_map _).symm⟩

end OracleMap

/-- Splitting the oracle messages of a view of an appended protocol into those of its two parts is
a lift. -/
theorem isLift_splitOracleMessages : (p₁ : OracleProtocolSpec) →
    (p₂ : Path p₁ → OracleProtocolSpec) → (v : ViewTranscript (p₁.append p₂)) →
    (splitOracleMessages p₁ p₂ v).IsLift
  | .pure _, _, _ => OracleMap.isLift_emptyLeft _
  | .liftBind (.message _) next, p₂, ⟨x, v⟩ =>
      isLift_splitOracleMessages (next x) (fun q => p₂ ⟨x, q⟩) v
  | .liftBind (.challenge _) next, p₂, ⟨_, v⟩ =>
      isLift_splitOracleMessages (next ⟨⟩) (fun q => p₂ ⟨⟨⟩, q⟩) v
  | .liftBind (.oracle _ _) next, p₂, ⟨_, v⟩ =>
      (OracleMap.isLift_sumAssocSymm _ _ _).comp ((OracleMap.isLift_id _).par
        (isLift_splitOracleMessages (next ⟨⟩) (fun q => p₂ ⟨⟨⟩, q⟩) v))

end Interactive
