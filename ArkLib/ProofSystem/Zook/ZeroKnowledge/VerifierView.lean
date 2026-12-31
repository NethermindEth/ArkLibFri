/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.Extractor
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptRun

/-! # The view of the honest verifier of a script

The view of the verifier of an oracle script in an honest run: the transcript with a marker in
place of each oracle message, and the log of the verifier's queries to the input oracles and to
the oracle messages. This is what a zero-knowledge simulator must produce.

The view is defined from `OracleVerifier.runWithLog`, which runs the verifier that the framework
compiles from the script. It is a function of the transcript of the honest run
(`honestView_eq_scriptRun`): the log is `verifierLog`, and `verifierLog_eq_traceOn` computes it
from the compiled verifier program by `VerifierComp.traceOn`.

This file is not specific to ZOOK. It is here until the interaction layer has a place for it.

## Main definitions

* `loggedRun`: the result and the query log of a computation whose queries are answered
  deterministically.
* `Choreo.VerifierComp.traceOn`: the queries of a verifier program along a route, with their
  answers, in order.
* `OracleView`: a view of the verifier with a log of its queries.
* `Choreo.honestView`: the view of the honest verifier of a script in a run with its honest
  prover.
* `Choreo.verifierLog`: the log of the queries of the script's verifier on a transcript.

## Main statements

* `Choreo.VerifierComp.loggedRun_run`: the log of a verifier program is `traceOn`.
* `Choreo.VerifierComp.traceOn_bind`, `traceOn_mapBundle`, `traceOn_ofFn_query`: the trace of a
  bind, of a program moved along an oracle map, and of a family of queries.
* `loggedRun_eq_of_cover`, `Choreo.VerifierComp.traceOn_eq_of_cover`: a logged run and the trace
  of a verifier program depend on the oracle data only at the queries that are made.
* `Choreo.honestView_eq_scriptRun`: the honest view is computed from the honest run.
* `Choreo.verifierLog_eq_traceOn`: the log of the verifier is the trace of its compiled program.
-/

@[expose] public section

namespace Interactive

open Interaction OracleComp OracleSpec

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
end Choreo

open Choreo

variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}

/-- The honest verifier's view of an oracle protocol. -/
abbrev OracleView (In : OracleBundle) (p : OracleProtocolSpec) : Type :=
  (v : ViewTranscript p) × QueryLog (pathBundle In p v.path).spec

namespace Choreo

/-- The view of the honest verifier in a run of the script with its honest prover. -/
def honestView [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) : ProbComp (OracleView In p) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw p))
    ((fun r ↦ (⟨toView p r.1.1, r.2⟩ : OracleView In p)) <$>
      (oracleVerifier s).runWithLog stmt d ((oracleReduction s).prover stmt d w))


/-- The log of the queries of the script's verifier on a transcript. -/
def verifierLog (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (tr : OracleTranscript p) :
    QueryLog (pathBundle In p (toView p tr).path).spec :=
  ((simulateQ ((pathBundle In p (toView p tr).path).answer (d, viewMessages p tr)).withLogging
    ((oracleVerifier s).verify stmt (toView p tr)).run).run).2

/-- The honest view is computed from the joint run. -/
theorem honestView_eq [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) :
    honestView s stmt d w =
      (fun o ↦ (⟨toView p o.1, verifierLog s stmt d o.1⟩ : OracleView In p)) <$>
        simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw p))
          (jointRun s stmt d w) := by
  unfold honestView jointRun
  rw [OracleVerifier.runWithLog_eq, ← run_toProverStrategy_eq_jointRunAux (s stmt) w d true]
  simp only [map_bind, simulateQ_bind, simulateQ_map]
  rfl


variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}

/-- The honest view is computed from the honest run of the script. -/
theorem honestView_eq_scriptRun [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) :
    honestView s stmt d w =
      (fun r ↦ (⟨toView p r.1, verifierLog s stmt d r.1⟩ : OracleView In p)) <$>
        scriptRun s stmt d w := by
  rw [honestView_eq]
  have h := map_drawnRunAux_core (s stmt) (uniformDraw p) w d true
  have h₂ := congrArg (Functor.map (fun r : OracleTranscript p × _ ↦
    (⟨toView p r.1, verifierLog s stmt d r.1⟩ : OracleView In p))) h
  simp only [Functor.map_map] at h₂
  exact h₂

/-- The log of the verifier is the trace of its compiled program. -/
theorem verifierLog_eq_traceOn
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (tr : OracleTranscript p) :
    verifierLog s stmt d tr =
      VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
        (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
        (d, viewMessages p tr)
        ((s stmt).toPublic.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _)) := by
  unfold verifierLog
  exact congrArg Prod.snd (VerifierComp.loggedRun_run
    (FullB := pathBundle In p (toView p tr).path)
    (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
    (d, viewMessages p tr) _)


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
