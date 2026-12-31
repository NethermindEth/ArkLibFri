/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptExecution

/-! # ZOOK: zero knowledge of a loop of scripts

The composition argument of Theorem 10.2 of [CFW26], for the loop combinator `Choreo.repeatUp`.
Level `i` has statements `X i`, words over `A i` at positions `ι i`, messages `Msg i`, randomness
`Rn i` and an encoding `enc i`. Round `i` is a script from level `i` to level `i + 1` with an
observation, and the tail is a script at level `n`.

If the observed runs of the rounds and of the tail are honest-verifier zero-knowledge on valid
fresh inputs, and each round has fresh output and maps valid inputs to valid outputs, then so is
the observed run of the loop, with the sum of the errors (`repeatUp_isFreshHVZK`). The observation
of the loop is `loopObservation`. The proof is an induction on the number of rounds that
generalises the tail, as `Choreo.repeatUp` recurses: the last round joins the tail by
`IsFreshHVZK.comp`.

## Main definitions

* `LoopView`, `loopQueries`, `loopObservation`: what the verifier sees of a loop.
* `loopError`: the error of a loop.

## Main statements

* `repeatUp_isFreshHVZK`: zero knowledge of a loop.
* `loopError_eq_sum`: the error of a loop is the sum of the errors of its rounds and of its tail.

## Correspondence with [CFW26]

* `repeatUp_isFreshHVZK`: the composition argument of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook
open Interactive Interactive.Choreo Interaction OracleComp

section Loop

variable {X ι A Msg Rn V : ℕ → Type} {b nq : ℕ → ℕ} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {X' W' ι' U A' : Type}

variable (ι A V b) in
/-- The verifier's view of `n` rounds of a loop followed by a tail with view `Vt` that makes `bt`
queries to its input word. It recurses as `Choreo.repeatUp` does: the last round joins the
tail. -/
def LoopView : ℕ → Type → ℕ → Type
  | 0, Vt, _ => Vt
  | n + 1, Vt, bt => LoopView n (CompView (V n) (ι (n + 1)) (A (n + 1)) Vt bt) (b n)

variable (b) in
/-- The number of queries that the verifier of a loop makes to the input word. -/
def loopQueries : ℕ → ℕ → ℕ
  | 0, bt => bt
  | n + 1, _ => loopQueries n (b n)

/-- The observation of a loop, from those of its rounds and of its tail. -/
def loopObservation
    (body : ∀ i, X i → Choreo .oracle (.base (wordSlot (ι i) (A i)).bundle)
      (wordSlot (ι (i + 1)) (A (i + 1))).bundle (Msg i × Rn i) (Msg (i + 1) × Rn (i + 1))
      (X (i + 1)) (p i))
    (obs : ∀ i, Observation (X i) (ι i) (A i) (p i) (V i) (b i) (ι (i + 1)) (A (i + 1))) :
    (n : ℕ) → {q : OracleProtocolSpec} → {Vt : Type} → {bt : ℕ} →
      Observation (X n) (ι n) (A n) q Vt bt ι' U →
      Observation (X 0) (ι 0) (A 0) (repeatProtocolSpec p n q) (LoopView ι A V b n Vt bt)
        (loopQueries b n bt) ι' U
  | 0, _, _, _, o => o
  | n + 1, _, _, _, o => loopObservation body obs n ((obs n).comp (body n) o)

/-- The error of a loop: the sum of the errors of its rounds and of its tail. -/
def loopError (ζ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, ζt => ζt
  | n + 1, ζt => loopError ζ n (ζ n + ζt)

/-- The error of a loop is the sum of the errors of its rounds and of its tail. -/
theorem loopError_eq_sum (ζ : ℕ → ℝ) : ∀ (n : ℕ) (ζt : ℝ),
    loopError ζ n ζt = ∑ i ∈ Finset.range n, ζ i + ζt
  | 0, ζt => by simp [loopError]
  | n + 1, ζt => by
    rw [loopError, loopError_eq_sum ζ n, Finset.sum_range_succ, add_assoc]

variable [∀ i, HasUniformChallenges (p i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Rn i)] [SampleableType ι']

/-- **Zero knowledge of a loop.** Take `n` rounds and a tail. Suppose that on valid fresh inputs
the observed run of the tail is honest-verifier zero-knowledge at level `n`, and that of each
round `i < n` is so for distinguishers that make `nq (i + 1)` queries, with a simulator that makes
`nq i` queries. Suppose that each of these rounds has fresh output, maps valid inputs to valid
outputs, and that its observation records its output word. Then the observed run of the loop is
honest-verifier zero-knowledge on valid fresh inputs, with the sum of the errors. -/
theorem repeatUp_isFreshHVZK
    (body : ∀ i, X i → Choreo .oracle (.base (wordSlot (ι i) (A i)).bundle)
      (wordSlot (ι (i + 1)) (A (i + 1))).bundle (Msg i × Rn i) (Msg (i + 1) × Rn (i + 1))
      (X (i + 1)) (p i))
    (obs : ∀ i, Observation (X i) (ι i) (A i) (p i) (V i) (b i) (ι (i + 1)) (A (i + 1)))
    (enc : ∀ i, Msg i × Rn i → ι i → A i) (valid : ∀ i, X i → Msg i → Prop)
    (pre : ∀ i, X i → (ι i → A i) → Msg i × Rn i →
      ProbComp (V i × (Fin (b i) → ι i) × X (i + 1) × Msg (i + 1)))
    (ζ : ℕ → ℝ) (t : ℕ) (ansT : X' → U → A') :
    ∀ (n : ℕ) {q : OracleProtocolSpec} [HasUniformChallenges q] {Vt : Type} {bt : ℕ}
      (tail : X n → Choreo .oracle (.base (wordSlot (ι n) (A n)).bundle) Out (Msg n × Rn n) W' X' q)
      (obsT : Observation (X n) (ι n) (A n) q Vt bt ι' U) (ζt : ℝ),
      (∀ i < n, IsFreshHVZK (scriptExecution (body i) (obs i) fun _ u ↦ u) (enc i) (valid i)
        (nq i) (nq (i + 1)) (ζ i)) →
      (∀ i < n, ∀ x y w, (scriptExecution (body i) (obs i) fun _ u ↦ u).run x y w =ᵈ
        (Execution.fresh (pre i) (enc (i + 1))).run x y w) →
      (∀ i < n, ∀ x f, valid i x f → ∀ rnd, ∀ a ∈ support (pre i x (enc i (f, rnd)) (f, rnd)),
        valid (i + 1) a.2.2.1 a.2.2.2) →
      (∀ i < n, ∀ x y tr, ((body i x).evalClaim y tr).2 = fun j ↦ (obs i x y tr).2.2 j) →
      IsFreshHVZK (scriptExecution tail obsT ansT) (enc n) (valid n) (nq n) t ζt →
      IsFreshHVZK (scriptExecution (repeatUp (m := .oracle) (T := X)
          (B := fun i ↦ (wordSlot (ι i) (A i)).bundle) (W := fun i ↦ Msg i × Rn i) (p := p) n
          (fun i ↦ body i) tail)
        (loopObservation body obs n obsT) ansT) (enc 0) (valid 0) (nq 0) t (loopError ζ n ζt)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h_tail => h_tail
  | n + 1, q, _, Vt, bt, tail, obsT, ζt, h_zk, h_run, h_valid, h_claim, h_tail => by
    have h_last : IsFreshHVZK (scriptExecution (fun x ↦ (body n x).bind tail)
        ((obs n).comp (body n) obsT) ansT) (enc n) (valid n) (nq n) t (ζ n + ζt) := by
      rw [scriptExecution_bind (body n) tail (obs n) (fun _ u ↦ u) obsT ansT
        (h_claim n (Nat.lt_succ_self n))]
      exact IsFreshHVZK.comp (h_zk n (Nat.lt_succ_self n)) (h_run n (Nat.lt_succ_self n)) rfl
        (h_valid n (Nat.lt_succ_self n)) h_tail
    exact repeatUp_isFreshHVZK body obs enc valid pre ζ t ansT n
      (fun x ↦ (body n x).bind tail) ((obs n).comp (body n) obsT) (ζ n + ζt)
      (fun i h_i ↦ h_zk i (Nat.lt_succ_of_lt h_i)) (fun i h_i ↦ h_run i (Nat.lt_succ_of_lt h_i))
      (fun i h_i ↦ h_valid i (Nat.lt_succ_of_lt h_i))
      (fun i h_i ↦ h_claim i (Nat.lt_succ_of_lt h_i)) h_last

end Loop

end Zook
