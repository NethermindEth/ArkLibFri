/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Chain
public import ArkLib.Interactive.Choreo.RunDistribution

/-! # ZOOK: a chain of joint runs is the honest execution of a chain

A script runs its stages one after the other and keeps the transcript of each stage.
`tailExecution` is the composition of the honest executions of the stages, whose view records the
queries of each verifier with the symbols that they read. This module relates the two: if the run
of every stage, read from its transcript, has the distribution of the execution of this stage, and
likewise for the last reduction, then the run of the whole chain, read from its transcripts, has the
distribution of `tailExecution` (`readTail_runTail`). The induction of `tailExecution` takes the
first stage off, and the loop of a script ends with its last stage; `runTail_eq_ofLoop` relates
these two orders.

The statement is about abstract runs `step` and `lastRun`; `ZeroKnowledge/Script.lean` applies it to
the script of ZOOK. The reader `sv` of a stage takes the input word of the stage, because the view
of a stage contains symbols of this word. The input word of stage `i + 1` is in the transcript of
stage `i`, and `word` reads it.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp

section Chain

variable {Tr : ℕ → Type} {TrL : ℕ → Type} {S : ℕ → Type}

/-- The transcripts of `n` stages from level `i` and of the last reduction at level `i + n`. The
index of a transcript is its level, so that the transcripts of the stages after the first need no
cast. -/
abbrev TailTranscript (Tr TrL : ℕ → Type) (n i : ℕ) : Type :=
  ((j : ℕ) → i ≤ j → j < i + n → Tr j) × ((j : ℕ) → j = i + n → TrL j)

/-- The transcript of a stage in front of the transcripts of the stages after it. -/
def TailTranscript.cons {n i : ℕ} (a : Tr i) (t : TailTranscript Tr TrL n (i + 1)) :
    TailTranscript Tr TrL (n + 1) i :=
  (fun j h h' ↦ if e : i = j then e ▸ a else t.1 j (by omega) (by omega),
    fun j h ↦ t.2 j (by omega))

/-- The transcripts of the stages after the first. -/
def TailTranscript.tail {n i : ℕ} (t : TailTranscript Tr TrL (n + 1) i) :
    TailTranscript Tr TrL n (i + 1) :=
  (fun j h h' ↦ t.1 j (by omega) (by omega), fun j h ↦ t.2 j (by omega))

/-- The first transcript of `cons`. -/
theorem TailTranscript.cons_head {n i : ℕ} (a : Tr i) (t : TailTranscript Tr TrL n (i + 1)) :
    (TailTranscript.cons a t).1 i le_rfl (by omega) = a := by
  simp [TailTranscript.cons]

/-- The other transcripts of `cons`. -/
theorem TailTranscript.tail_cons {n i : ℕ} (a : Tr i) (t : TailTranscript Tr TrL n (i + 1)) :
    (TailTranscript.cons a t).tail = t := by
  refine Prod.ext (funext fun j ↦ funext fun h ↦ funext fun h' ↦ ?_) rfl
  exact dite_eq_right (by omega)

/-- `n` stages from level `i`, then the last reduction, with the first stage in front. -/
def runTail (step : ∀ i, S i → ProbComp (Tr i × S (i + 1)))
    (lastRun : ∀ i, S i → ProbComp (TrL i)) :
    (n i : ℕ) → S i → ProbComp (TailTranscript Tr TrL n i)
  | 0, i, s => (fun a ↦ (fun _ h h' ↦ absurd h' (by omega), fun _ h ↦ h ▸ a)) <$> lastRun i s
  | n + 1, i, s => do
      let o ← step i s
      let t ← runTail step lastRun n (i + 1) o.2
      pure (.cons o.1 t)

variable {X ι A Msg Rn Vs Vb : ℕ → Type} {bs bb : ℕ → ℕ}

/-- The view of `tailExecution` and the queries to its input oracle, read from the transcripts and
the input word `y`. -/
def readTail (sv : ∀ i, (ι i → A i) → Tr i → Vs i) (sq : ∀ i, Tr i → Fin (bs i) → ι i)
    (word : ∀ i, Tr i → ι (i + 1) → A (i + 1)) (lv : ∀ i, TrL i → Vb i × (Fin (bb i) → ι i)) :
    (n i : ℕ) → (ι i → A i) → TailTranscript Tr TrL n i →
      TailView ι A Vs Vb bs bb n i × (Fin (tailQueries bs bb n i) → ι i)
  | 0, i, _, t => lv i (t.2 i rfl)
  | n + 1, i, y, t =>
      let a := t.1 i le_rfl (by omega)
      let u := readTail sv sq word lv n (i + 1) (word i a) t.tail
      ((sv i y a, (u.2, fun k ↦ word i a (u.2 k)), u.1), sq i a)

variable [∀ i, SampleableType (Rn i)]

/-- **The run of a chain, read from its transcripts, is the honest execution of the chain.** The
reading `st` of a state gives the statement, the input word and the witness of the execution.
`h_step` says that the joint distribution of the view, the queries, the word sent and the next
state is that of the execution of the stage. In particular the next state holds the word sent. -/
theorem readTail_runTail
    (step : ∀ i, S i → ProbComp (Tr i × S (i + 1))) (lastRun : ∀ i, S i → ProbComp (TrL i))
    (st : ∀ i, S i → X i × (ι i → A i) × (Msg i × Rn i))
    (sv : ∀ i, (ι i → A i) → Tr i → Vs i) (sq : ∀ i, Tr i → Fin (bs i) → ι i)
    (word : ∀ i, Tr i → ι (i + 1) → A (i + 1)) (lv : ∀ i, TrL i → Vb i × (Fin (bb i) → ι i))
    (enc : ∀ i, Msg i × Rn i → ι i → A i)
    (pre : ∀ i, X i → (ι i → A i) → Msg i × Rn i →
      ProbComp (Vs i × (Fin (bs i) → ι i) × X (i + 1) × Msg (i + 1)))
    (last : ∀ i, Execution (X i) (ι i) (A i) (Msg i × Rn i) (Vb i) (bb i)
      Unit Unit Unit Unit Unit)
    (h_step : ∀ i s,
      (fun o ↦ ((sv i (st i s).2.1 o.1, sq i o.1, word i o.1), st (i + 1) o.2)) <$> step i s =ᵈ
        (fun e ↦ ((e.view, e.queries, e.under), (e.stmt, e.under, e.wit))) <$>
          (Execution.fresh (pre i) (enc (i + 1))).run (st i s).1 (st i s).2.1 (st i s).2.2)
    (h_last : ∀ i s, lv i <$> lastRun i s =ᵈ
      (fun e ↦ (e.view, e.queries)) <$> (last i).run (st i s).1 (st i s).2.1 (st i s).2.2) :
    ∀ (n i : ℕ) (s : S i),
      readTail sv sq word lv n i (st i s).2.1 <$> runTail step lastRun n i s =ᵈ
        (fun e ↦ (e.view, e.queries)) <$>
          (tailExecution enc pre last n i).run (st i s).1 (st i s).2.1 (st i s).2.2
  | 0, i, s => by
      refine EvalDistEq.trans ?_ (h_last i s)
      rw [runTail, Functor.map_map]
      exact EvalDistEq.refl _
  | n + 1, i, s => by
      -- the next state holds the word sent
      have h_word : ∀ o ∈ support (step i s), (st (i + 1) o.2).2.1 = word i o.1 := by
        intro o h_o
        have h_mem := Set.mem_image_of_mem
          (fun o ↦ ((sv i (st i s).2.1 o.1, sq i o.1, word i o.1), st (i + 1) o.2)) h_o
        rw [← support_map, OracleComp.support_eq_of_evalDistEq (h_step i s), support_map] at h_mem
        obtain ⟨e, -, h_e⟩ := h_mem
        exact (congrArg (fun x ↦ x.2.2.1) h_e).symm.trans (congrArg (fun x ↦ x.1.2.2) h_e)
      -- the rest of the execution, from the readings of the stage
      let rest (x : (Vs i × (Fin (bs i) → ι i) × (ι (i + 1) → A (i + 1))) ×
          (X (i + 1) × (ι (i + 1) → A (i + 1)) × (Msg (i + 1) × Rn (i + 1)))) :
          ProbComp (TailView ι A Vs Vb bs bb (n + 1) i ×
            (Fin (tailQueries bs bb (n + 1) i) → ι i)) :=
        (fun e ↦ ((x.1.1, (e.queries, fun k ↦ x.1.2.2 (e.queries k)), e.view), x.1.2.1)) <$>
          (tailExecution enc pre last n (i + 1)).run x.2.1 x.2.2.1 x.2.2.2
      have h_right : (fun e ↦ (e.view, e.queries)) <$>
          (tailExecution enc pre last (n + 1) i).run (st i s).1 (st i s).2.1 (st i s).2.2 =
          ((fun e ↦ ((e.view, e.queries, e.under), (e.stmt, e.under, e.wit))) <$>
            (Execution.fresh (pre i) (enc (i + 1))).run (st i s).1 (st i s).2.1 (st i s).2.2) >>=
            rest := by
        rw [bind_map_left]
        refine (map_bind _ _ _).trans (bind_congr fun e₁ ↦ ?_)
        refine (map_bind _ _ _).trans ?_
        rw [map_eq_bind_pure_comp]
        exact bind_congr fun e₂ ↦ map_pure _ _
      rw [h_right]
      refine EvalDistEq.trans ?_ ((h_step i s).bind_left rest)
      rw [runTail, map_bind, bind_map_left]
      refine OracleComp.EvalDistEq.bind_congr_of_support _ fun o h_o ↦ ?_
      have ih := (readTail_runTail step lastRun st sv sq word lv enc pre last h_step h_last n
        (i + 1) o.2).map fun u ↦
          ((sv i (st i s).2.1 o.1, (u.2, fun k ↦ word i o.1 (u.2 k)), u.1), sq i o.1)
      rw [Functor.map_map, Functor.map_map] at ih
      refine EvalDistEq.trans ?_ ih
      rw [h_word o h_o, map_bind, map_eq_bind_pure_comp]
      refine EvalDistEq.bind_right _ fun t ↦ ?_
      rw [map_pure]
      simp only [Function.comp_apply, readTail, TailTranscript.cons_head, TailTranscript.tail_cons]
      exact EvalDistEq.refl _

/-! ### The first stages of a chain -/

/-- `n` stages from level `0`, with the last stage at the end: the transcripts of the stages, and
what stage `n` starts from. -/
def runPrefix (step : ∀ i, S i → ProbComp (Tr i × S (i + 1))) (s : S 0) :
    (n : ℕ) → ProbComp (((i : Fin n) → Tr i) × S n)
  | 0 => pure (fun i ↦ i.elim0, s)
  | n + 1 => do
      let r ← runPrefix step s n
      let o ← step n r.2
      pure (Fin.snoc (α := fun i : Fin (n + 1) ↦ Tr i) r.1 o.1, o.2)

/-- The transcripts of `i` stages followed by those of `n` more stages and of the last reduction. -/
def glue {i n N : ℕ} (h : i + n = N) (r : (j : Fin i) → Tr j) (t : TailTranscript Tr TrL n i) :
    ((j : Fin N) → Tr j) × TrL N :=
  (fun j ↦ if h' : (j : ℕ) < i then r ⟨j, h'⟩ else t.1 j (by omega) (by omega), t.2 N h.symm)

/-- The transcripts of a chain from level `0`, indexed by levels. -/
def ofLoop {N : ℕ} (t : ((j : Fin N) → Tr j) × TrL N) : TailTranscript Tr TrL N 0 :=
  (fun j _ h ↦ t.1 ⟨j, by omega⟩, fun j h ↦ (show N = j by omega) ▸ t.2)

/-- With no stage in front, `ofLoop` inverts `glue`. -/
theorem ofLoop_glue {N : ℕ} (r : (j : Fin 0) → Tr j) (t : TailTranscript Tr TrL N 0) :
    ofLoop (glue (Nat.zero_add N) r t) = t := by
  refine Prod.ext (funext fun j ↦ funext fun h ↦ funext fun h' ↦ ?_)
    (funext fun j ↦ funext fun h ↦ ?_)
  · simp [ofLoop, glue]
  · obtain rfl : N = j := by omega
    rfl

/-- One stage moves from the front of the tail to the end of the prefix. -/
theorem glue_cons {i n N : ℕ} (h : i + (n + 1) = N) (r : (j : Fin i) → Tr j) (a : Tr i)
    (t : TailTranscript Tr TrL n (i + 1)) :
    glue h r (.cons a t) =
      glue (by omega) (Fin.snoc (α := fun j : Fin (i + 1) ↦ Tr j) r a) t := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  obtain ⟨j, h_j⟩ := j
  simp only [glue, TailTranscript.cons]
  rcases lt_trichotomy j i with h₁ | rfl | h₁
  · rw [dite_eq_left h₁, dite_eq_left (show j < i + 1 by omega)]
    exact (Fin.snoc_castSucc (α := fun j : Fin (i + 1) ↦ Tr j) a r ⟨j, h₁⟩).symm
  · rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl, dite_eq_left (Nat.lt_succ_self _)]
    exact (Fin.snoc_last (α := fun k : Fin (j + 1) ↦ Tr k) a r).symm
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- **The chain from both ends.** The first `i` stages, then the tail with its first stage in
front, are the whole chain with its last stage at the end. -/
theorem runPrefix_runTail (step : ∀ i, S i → ProbComp (Tr i × S (i + 1)))
    (lastRun : ∀ i, S i → ProbComp (TrL i)) (s : S 0) {N : ℕ} : ∀ (n i : ℕ) (h : i + n = N),
    (do
      let r ← runPrefix step s i
      let t ← runTail step lastRun n i r.2
      pure (glue h r.1 t)) = (do
      let r ← runPrefix step s N
      let o ← lastRun N r.2
      pure (r.1, o))
  | 0, i, h => by
      obtain rfl : i = N := h
      refine bind_congr fun r ↦ ?_
      rw [runTail, bind_map_left]
      refine bind_congr fun a ↦ congrArg pure (Prod.ext (funext fun j ↦ ?_) rfl)
      exact dite_eq_left j.isLt
  | n + 1, i, h => by
      rw [← runPrefix_runTail step lastRun s n (i + 1) (by omega)]
      simp only [runPrefix, runTail, bind_assoc, pure_bind, glue_cons]

/-- The chain from level `0`, with its first stage in front, is the loop of its stages followed by
the last reduction. -/
theorem runTail_eq_ofLoop (step : ∀ i, S i → ProbComp (Tr i × S (i + 1)))
    (lastRun : ∀ i, S i → ProbComp (TrL i)) (s : S 0) (N : ℕ) :
    runTail step lastRun N 0 s = (do
      let r ← runPrefix step s N
      let o ← lastRun N r.2
      pure (ofLoop (r.1, o))) := by
  have h := congrArg (fun z ↦ ofLoop <$> z)
    (runPrefix_runTail step lastRun s N 0 (Nat.zero_add N))
  simp only [runPrefix, pure_bind, map_bind, map_pure, ofLoop_glue, bind_pure] at h
  exact h

end Chain

end Zook

end Whir
