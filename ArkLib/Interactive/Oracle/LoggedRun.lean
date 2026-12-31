/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Relation.OracleBundle
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-! # The log of a computation with deterministic answers

`loggedRun impl oa` runs the computation `oa`, answers its queries by `impl`, and returns the
result with the log of the queries. The log of a verifier of an oracle protocol on given oracle
data has this form.

## Main definitions

* `loggedRun`: the result and the query log of a computation whose queries are answered
  deterministically.

## Main statements

* `loggedRun_bind`, `loggedRun_query`, `loggedRun_map`: the log of a bind, of a query and of a
  map.
* `loggedRun_simulateQ`: the log of a computation whose queries are implemented by computations
  over another interface.
* `loggedRun_eq_of_cover`: a logged run depends on the answers only at the queries that are made.
-/

@[expose] public section

namespace Interactive

open OracleComp OracleSpec

section Log

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}

/-- The result and the query log of a computation whose queries `impl` answers. -/
def loggedRun (impl : QueryImpl spec Id) (oa : OracleComp spec α) : α × QueryLog spec :=
  (simulateQ impl.withLogging oa).run

@[simp] theorem loggedRun_pure (impl : QueryImpl spec Id) (a : α) :
    loggedRun impl (pure a : OracleComp spec α) = (a, []) := by
  simp [loggedRun]
  rfl

theorem loggedRun_bind (impl : QueryImpl spec Id) (oa : OracleComp spec α)
    (f : α → OracleComp spec β) :
    loggedRun impl (oa >>= f) =
      ((loggedRun impl (f (loggedRun impl oa).1)).1,
        (loggedRun impl oa).2 ++ (loggedRun impl (f (loggedRun impl oa).1)).2) := by
  simp [loggedRun, simulateQ_bind, WriterT.run_bind]
  rfl

theorem loggedRun_query (impl : QueryImpl spec Id) (t : spec.Domain) :
    loggedRun impl (liftM (spec.query t)) = (impl t, [⟨t, impl t⟩]) := by
  simp [loggedRun]
  rfl

theorem loggedRun_map (impl : QueryImpl spec Id) (oa : OracleComp spec α) (f : α → β) :
    loggedRun impl (f <$> oa) = (f (loggedRun impl oa).1, (loggedRun impl oa).2) := by
  rw [← bind_pure_comp, loggedRun_bind]
  simp

theorem loggedRun_fst (impl : QueryImpl spec Id) (oa : OracleComp spec α) :
    (loggedRun impl oa).1 = simulateQ impl oa := by
  have := QueryImpl.fst_map_run_withLogging impl oa
  exact this


/-- Rerouting: the log of a computation whose queries are implemented by computations over
another interface is the concatenation of the logs of those implementations. -/
theorem loggedRun_simulateQ {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
    (impl' : QueryImpl spec' Id) (tr : QueryImpl spec (OracleComp spec'))
    (impl : QueryImpl spec Id) (h : ∀ t, simulateQ impl' (tr t) = impl t)
    (oa : OracleComp spec α) :
    loggedRun impl' (simulateQ tr oa) =
      ((loggedRun impl oa).1,
        (loggedRun impl oa).2.flatMap fun e => (loggedRun impl' (tr e.1)).2) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rw [simulateQ_bind, loggedRun_bind, loggedRun_bind, loggedRun_query, simulateQ_spec_query,
        ih]
      have h_t : (loggedRun impl' (tr t)).1 = impl t := by rw [loggedRun_fst, h]
      simp [h_t]

/-- Locality of a logged run: a second way to answer queries that agrees with the first on every
query in the log gives the same result and the same log. -/
theorem loggedRun_eq_of_cover (impl impl' : QueryImpl spec Id) (oa : OracleComp spec α)
    (h : ∀ e ∈ (loggedRun impl oa).2, impl' e.1 = e.2) :
    loggedRun impl' oa = loggedRun impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
      rw [loggedRun_bind, loggedRun_query] at h
      have h_t : impl' t = impl t := h ⟨t, impl t⟩ (by simp)
      rw [loggedRun_bind, loggedRun_bind, loggedRun_query, loggedRun_query, h_t,
        ih (impl t) fun e h_e ↦ h e (by simp [h_e])]

end Log

end Interactive
