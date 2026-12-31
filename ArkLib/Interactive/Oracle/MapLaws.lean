/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Oracle.LiftContext

/-! # Equalities of oracle maps

Two oracle maps are equal when they have the same data map and the same query implementation
(`OracleMap.ext'`). This file proves the equalities between compositions, pairings and projections
that the laws of compiled verifiers use.

## Main statements

* `OracleMap.ext'`, `OracleMap.comp_assoc`, `OracleMap.par_id_comp_pair`: equalities of oracle
  maps.
* `OracleMap.fst_comp_pair`, `OracleMap.snd_comp_pair`, `OracleMap.pair_comp`: projections and
  compositions of a pairing.
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

namespace OracleMap

variable {In Mid Out Other B : OracleBundle}

/-- Two oracle maps with the same data map and the same query implementation are equal. -/
theorem ext' {g h : OracleMap In Out} (h_f : g.f = h.f) (h_impl : ∀ q, g.impl q = h.impl q) :
    g = h := by
  obtain ⟨f, impl, law⟩ := g
  obtain ⟨f', impl', law'⟩ := h
  obtain rfl : f = f' := h_f
  obtain rfl : impl = impl' := QueryImpl.ext h_impl
  rfl

/-- The identity map does not change the data. -/
@[simp] theorem id_f (x : In.Data) : (OracleMap.id In).f x = x := rfl

/-- Composition of oracle maps is associative. -/
theorem comp_assoc (g : OracleMap Mid Out) (h : OracleMap In Mid) (k : OracleMap B In) :
    (g.comp h).comp k = g.comp (h.comp k) :=
  ext' rfl fun q ↦ by
    simp only [OracleMap.comp, QueryImpl.apply_compose, QueryImpl.simulateQ_compose]

/-- A map on the left of a sum, after a pair. -/
theorem par_id_comp_pair (m : OracleMap In Mid) (route : OracleMap B In) (x : OracleMap B Out) :
    (m.par (OracleMap.id Out)).comp (route.pair x) = (m.comp route).pair x :=
  ext' rfl fun q ↦ by
    cases q with
    | inl q =>
      simp only [OracleMap.comp, OracleMap.par, OracleMap.pair, OracleMap.fst,
        QueryImpl.apply_compose]
      rw [← QueryImpl.simulateQ_compose]
      exact congrArg (fun impl ↦ simulateQ impl (m.impl q)) (QueryImpl.ext fun t ↦ by simp)
    | inr q =>
      simp only [OracleMap.comp, OracleMap.par, OracleMap.pair, OracleMap.snd, OracleMap.id,
        QueryImpl.apply_compose, simulateQ_query]
      simp

/-- Dropping the empty bundle that `emptyLeft` adds gives the map back. -/
theorem snd_comp_emptyLeft_comp (msgs : OracleMap B In) :
    (OracleMap.snd OracleBundle.empty In).comp ((OracleMap.emptyLeft In).comp msgs) = msgs :=
  ext' rfl fun q ↦ by
    simp [OracleMap.comp, OracleMap.snd, OracleMap.emptyLeft]

section Split

variable {L R B' : OracleBundle} (S : OracleMap B' (L.sum R)) (msgs : OracleMap B (In.sum B'))

/-- The first oracle of a bundle, after the tail of the bundle is split. -/
theorem fst_comp_fst_comp_split :
    (OracleMap.fst In L).comp ((OracleMap.fst (In.sum L) R).comp
      (((OracleMap.sumAssocSymm In L R).comp ((OracleMap.id In).par S)).comp msgs)) =
      (OracleMap.fst In B').comp msgs :=
  ext' rfl fun q ↦ by
    simp [OracleMap.comp, OracleMap.fst, OracleMap.sumAssocSymm, OracleMap.par, OracleMap.id]

/-- The left part of the tail of a bundle, after the tail is split. -/
theorem snd_comp_fst_comp_split :
    (OracleMap.snd In L).comp ((OracleMap.fst (In.sum L) R).comp
      (((OracleMap.sumAssocSymm In L R).comp ((OracleMap.id In).par S)).comp msgs)) =
      (OracleMap.fst L R).comp (S.comp ((OracleMap.snd In B').comp msgs)) :=
  ext' rfl fun q ↦ by
    simp [OracleMap.comp, OracleMap.fst, OracleMap.snd, OracleMap.sumAssocSymm, OracleMap.par,
      OracleMap.id]

/-- The right part of the tail of a bundle, after the tail is split. -/
theorem snd_comp_split :
    (OracleMap.snd (In.sum L) R).comp
      (((OracleMap.sumAssocSymm In L R).comp ((OracleMap.id In).par S)).comp msgs) =
      (OracleMap.snd L R).comp (S.comp ((OracleMap.snd In B').comp msgs)) :=
  ext' rfl fun q ↦ by
    simp [OracleMap.comp, OracleMap.fst, OracleMap.snd, OracleMap.sumAssocSymm, OracleMap.par,
      OracleMap.id]

end Split

/-- A pair of maps after a map is the pair of the composites. -/
theorem pair_comp (h : OracleMap In Mid) (g : OracleMap In Out) (φ : OracleMap B In) :
    (h.pair g).comp φ = (h.comp φ).pair (g.comp φ) :=
  ext' rfl fun q ↦ by
    cases q <;> rfl

/-- The left component of a pair of maps. -/
theorem fst_comp_pair (h : OracleMap In Mid) (g : OracleMap In Out) :
    (OracleMap.fst Mid Out).comp (h.pair g) = h :=
  ext' rfl fun q ↦ by simp [OracleMap.comp, OracleMap.fst, OracleMap.pair]

/-- The right component of a pair of maps. -/
theorem snd_comp_pair (h : OracleMap In Mid) (g : OracleMap In Out) :
    (OracleMap.snd Mid Out).comp (h.pair g) = g :=
  ext' rfl fun q ↦ by simp [OracleMap.comp, OracleMap.snd, OracleMap.pair]

end OracleMap

end Interactive
