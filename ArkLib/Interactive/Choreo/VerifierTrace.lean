/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Context
public import ArkLib.Interactive.Oracle.LoggedRun

/-! # The queries of a verifier program

`VerifierComp.traceOn route D prog` is the list of the queries that the verifier program `prog`
makes on the oracle data `D` when it runs through `route`, with their answers, in order. It is
the log of `prog.run route` (`VerifierComp.loggedRun_run`). A verifier program makes no query after
a failed check.

## Main definitions

* `Choreo.VerifierComp.traceOn`: the queries of a verifier program along a route, with their
  answers, in order.

## Main statements

* `Choreo.VerifierComp.loggedRun_run`: the log of a verifier program is `traceOn`.
* `Choreo.VerifierComp.traceOn_bind`, `traceOn_mapBundle`, `traceOn_ofFn_query`: the trace of a
  bind, of a program moved along an oracle map, and of a family of queries.
* `Choreo.VerifierComp.traceOn_eq_of_cover`: the trace of a verifier program depends on the oracle
  data only at the queries that are made.
-/

@[expose] public section

namespace Interactive

open Interaction OracleComp OracleSpec

namespace Choreo
namespace VerifierComp

variable {FullB : OracleBundle} {c : OracleScope} {α β : Type}

/-- The queries that `prog.run route` makes to `FullB` on the data `D`, with their answers, in
order. It makes none after the first failed check. -/
def traceOn (route : OracleMap FullB c.bundle) (D : FullB.Data) :
    VerifierComp c α → QueryLog FullB.spec
  | .pure _ => []
  | .queryThen (o := o) h q k =>
      (loggedRun (FullB.answer D) ((h.comp route).impl q)).2 ++
        traceOn route D (k (o.I.answer (h.f (route.f D)) q))
  | .checkThen _ ok k => if ok then traceOn route D k else []

/-- The logged run of a verifier program: its verdict is that of `eval`, and its log is
`traceOn`. -/
theorem loggedRun_run (route : OracleMap FullB c.bundle) (D : FullB.Data) :
    (prog : VerifierComp c α) →
    loggedRun (FullB.answer D) (prog.run route).run =
      (if (prog.eval (route.f D)).1.all VerifierCheck.holds then
          some (prog.eval (route.f D)).2 else none, traceOn route D prog)
  | .pure _ => by
      simp only [run, OptionT.run_mk, eval, traceOn]
      rfl
  | .queryThen (o := o) h q k => by
      simp only [run, OptionT.run_mk, loggedRun_bind, traceOn, eval]
      have h_ans : (loggedRun (FullB.answer D) ((h.comp route).impl q)).1 =
          o.I.answer (h.f (route.f D)) q := by
        rw [loggedRun_fst, (h.comp route).law D q]
        rfl
      rw [h_ans, loggedRun_run route D (k _)]
      rfl
  | .checkThen name ok k => by
      cases ok
      · simp [run, eval, traceOn]
      · simp only [run, OptionT.run_mk, eval, traceOn, ite_true]
        rw [loggedRun_run route D k]
        simp


/-- A verifier program moved along an oracle map queries through the composed route. -/
theorem traceOn_mapBundle {c' : OracleScope} (m : OracleMap c'.bundle c.bundle)
    (route : OracleMap FullB c'.bundle) (D : FullB.Data) :
    (prog : VerifierComp c α) →
    traceOn route D (prog.mapBundle m) = traceOn (m.comp route) D prog
  | .pure _ => rfl
  | .queryThen h q k => by
      simp only [mapBundle, traceOn]
      rw [traceOn_mapBundle m route D (k _)]
      have h_impl : ((h.comp m).comp route).impl q = (h.comp (m.comp route)).impl q := by
        simp only [OracleMap.comp, QueryImpl.apply_compose, QueryImpl.simulateQ_compose]
      rw [h_impl]
      rfl
  | .checkThen _ ok k => by
      simp only [mapBundle, traceOn, traceOn_mapBundle m route D k]

/-- The trace of a bind: the trace of the first program, then that of the second if every check
of the first holds. -/
theorem traceOn_bind (route : OracleMap FullB c.bundle) (D : FullB.Data)
    (f : α → VerifierComp c β) :
    (prog : VerifierComp c α) →
    traceOn route D (prog.bind f) = traceOn route D prog ++
      if (prog.eval (route.f D)).1.all VerifierCheck.holds then
        traceOn route D (f (prog.eval (route.f D)).2) else []
  | .pure _ => by simp [VerifierComp.bind, traceOn, eval]
  | .queryThen h q k => by
      simp only [VerifierComp.bind, traceOn, eval, List.append_assoc]
      rw [traceOn_bind route D f (k _)]
      rfl
  | .checkThen _ ok k => by
      cases ok
      · simp [VerifierComp.bind, traceOn, eval]
      · simp only [VerifierComp.bind, traceOn, eval, ite_true]
        rw [traceOn_bind route D f k]
        simp

end VerifierComp

namespace VerifierComp

variable {FullB : OracleBundle} {c : OracleScope} {α β : Type}

/-- The trace of a monadic bind. -/
theorem traceOn_monadBind (route : OracleMap FullB c.bundle) (D : FullB.Data)
    (prog : VerifierComp c α) (f : α → VerifierComp c β) :
    traceOn route D (prog >>= f) = traceOn route D prog ++
      if (prog.eval (route.f D)).1.all VerifierCheck.holds then
        traceOn route D (f (prog.eval (route.f D)).2) else [] :=
  traceOn_bind route D f prog

/-- The trace of a query: the queries that its handle makes along the route. -/
theorem traceOn_query {c₀ : OracleScope} [PrefixOf c₀ c] {o : OracleSlot}
    (route : OracleMap FullB c.bundle) (D : FullB.Data) (h : OracleHandle c₀ o) (q : o.Query) :
    traceOn route D (VerifierComp.query (c := c) h q) =
      (loggedRun (FullB.answer D) (((h.weaken (c := c)).comp route).impl q)).2 := by
  simp [VerifierComp.query, traceOn]

/-- The trace of a family of programs that make no check: their traces in order. -/
theorem traceOn_ofFn (route : OracleMap FullB c.bundle) (D : FullB.Data) :
    (n : ℕ) → {β : Fin n → Type} → (f : (i : Fin n) → VerifierComp c (β i)) →
    (∀ i, ((f i).eval (route.f D)).1 = []) →
    traceOn route D (ofFn n f) = (List.finRange n).flatMap fun i ↦ traceOn route D (f i)
  | 0, _, _, _ => by
    simp only [ofFn, List.finRange_zero, List.flatMap_nil]
    rfl
  | n + 1, _, f, h => by
    have ih := traceOn_ofFn route D n (fun i ↦ f i.succ) fun i ↦ h i.succ
    have h_cs := eval_ofFn_of_checks_eq_nil (route.f D) n (fun i ↦ f i.succ) fun i ↦ h i.succ
    simp only [ofFn, traceOn_monadBind, h 0, h_cs, ih, List.all_nil, ite_true,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simp [traceOn]

/-- A family of queries makes no check. -/
theorem eval_ofFn_query_fst {c₀ : OracleScope} [PrefixOf c₀ c] {o : OracleSlot}
    (d : c.bundle.Data) (h : OracleHandle c₀ o) (n : ℕ) (q : Fin n → o.Query) :
    ((ofFn n fun i ↦ VerifierComp.query (c := c) h (q i)).eval d).1 = [] := by
  rw [eval_ofFn_of_checks_eq_nil d n _ fun i ↦ by simp]

/-- The trace of a family of queries. -/
theorem traceOn_ofFn_query {c₀ : OracleScope} [PrefixOf c₀ c] {o : OracleSlot}
    (route : OracleMap FullB c.bundle) (D : FullB.Data) (h : OracleHandle c₀ o) (n : ℕ)
    (q : Fin n → o.Query) :
    traceOn route D (ofFn n fun i ↦ VerifierComp.query (c := c) h (q i)) =
      (List.finRange n).flatMap fun i ↦
        (loggedRun (FullB.answer D) (((h.weaken (c := c)).comp route).impl (q i))).2 := by
  rw [traceOn_ofFn route D n _ fun i ↦ by simp]
  simp only [traceOn_query]

/-- The trace of a check: none. -/
theorem traceOn_check (route : OracleMap FullB c.bundle) (D : FullB.Data) (name : String)
    (ok : Bool) : traceOn route D (VerifierComp.check (c := c) name ok) = [] := by
  cases ok <;> rfl

/-- Locality of the trace of a verifier program. If the data `D'` answers every query in the trace
on `D` as `D` does, the program makes the same queries on `D'`, and it accepts on `D'` exactly
when it accepts on `D`. If it accepts, it returns the same value. -/
theorem traceOn_eq_of_cover (route : OracleMap FullB c.bundle) (D D' : FullB.Data) :
    (prog : VerifierComp c α) →
    (∀ e ∈ traceOn route D prog, FullB.answer D' e.1 = e.2) →
    traceOn route D' prog = traceOn route D prog ∧
      ((prog.eval (route.f D')).1.all VerifierCheck.holds =
        (prog.eval (route.f D)).1.all VerifierCheck.holds) ∧
      ((prog.eval (route.f D)).1.all VerifierCheck.holds →
        (prog.eval (route.f D')).2 = (prog.eval (route.f D)).2)
  | .pure _, _ => ⟨rfl, rfl, fun _ ↦ rfl⟩
  | .queryThen (o := o) h q k, h_c => by
      simp only [traceOn, List.mem_append] at h_c
      have h_log := loggedRun_eq_of_cover (FullB.answer D) (FullB.answer D')
        ((h.comp route).impl q) fun e h_e ↦ h_c e (Or.inl h_e)
      have h_ans : o.I.answer (h.f (route.f D')) q = o.I.answer (h.f (route.f D)) q := by
        have h₁ := congrArg Prod.fst h_log
        rw [loggedRun_fst, loggedRun_fst, (h.comp route).law D q, (h.comp route).law D' q] at h₁
        exact h₁
      have ih := traceOn_eq_of_cover route D D' (k (o.I.answer (h.f (route.f D)) q))
        fun e h_e ↦ h_c e (Or.inr h_e)
      simp only [traceOn, eval, h_ans, h_log]
      exact ⟨congrArg _ ih.1, ih.2⟩
  | .checkThen name ok k, h_c => by
      cases ok
      · simp [traceOn, eval]
      · simp only [traceOn, ite_true] at h_c
        have ih := traceOn_eq_of_cover route D D' k h_c
        simp only [traceOn, ite_true, eval, List.all_cons]
        exact ⟨ih.1, congrArg _ ih.2.1, fun h ↦ ih.2.2 (by simpa using h)⟩

end VerifierComp

end Choreo

end Interactive
