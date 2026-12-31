/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.UniformQueryZK.Script

/-! # Zero knowledge of a loop of scripts

The composition argument of Theorem 10.2 of [CFW26], for the loop combinator `Choreo.repeatUp`.
Level `i` has statements `X i`, words over `A i` at positions `ι i`, messages `Msg i`, randomness
`Rn i` and an encoding `enc i`. Round `i` is a script from level `i` to level `i + 1` with an
observation, and the tail is a script at level `n`.

If the observed runs of the rounds and of the tail are honest-verifier zero-knowledge on valid
fresh inputs, and each round has fresh output and maps valid inputs to valid outputs, then so is
the observed run of the loop, with the sum of the errors (`repeatUp_hvzk`). The observation of the
loop is `loopObservation` and its simulator is `loopSimulator`. The proof is an induction on the
number of rounds that generalises the tail, as `Choreo.repeatUp` recurses: the last round joins
the tail by `HVZKOn.comp_of_hasFreshOutput`.

## Main definitions

* `LoopView`, `loopQueries`, `loopObservation`: what the verifier sees of a loop.
* `LoopState`, `loopSimulator`, `loopSel`: the simulator of a loop.
* `loopError`: the error of a loop.

## Main statements

* `repeatUp_hvzk`: zero knowledge of a loop.
* `loopError_eq_sum`: the error of a loop is the sum of the errors of its rounds and of its tail.

## Correspondence with [CFW26]

* `repeatUp_hvzk`: the composition argument of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Interactive.UniformQueryZK
open Interactive Interactive.Choreo Interaction OracleComp

section Loop

variable {X ι A Msg Rn V : ℕ → Type} {b nq : ℕ → ℕ} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {X' W' ι' U A' S O : Type} {t : ℕ}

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
    (body : ∀ i, X i → Choreo .oracle (.base (OracleSlot.word (ι i) (A i)).bundle)
      (OracleSlot.word (ι (i + 1)) (A (i + 1))).bundle (Msg i × Rn i) (Msg (i + 1) × Rn (i + 1))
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

/-- The positions of the queries of the verifier of a loop among those of its simulator. -/
def loopSel (selS : ∀ i, Fin (b i) → Fin (nq i)) :
    (n : ℕ) → {bt : ℕ} → (Fin bt → Fin (nq n)) → Fin (loopQueries b n bt) → Fin (nq 0)
  | 0, _, selT => selT
  | n + 1, _, _ => loopSel selS n (selS n)

variable (Ts : ℕ → Type → Type → Type)

variable (ι A V b) in
/-- The state of the simulator of a loop, for a tail whose simulator has state `Tt` and whose
verifier has view `Vt` and makes `bt` queries. `E` is the type of the queries of the distinguisher
with the data under them, and `O` the type of its output. -/
def LoopState (E O : Type) : ℕ → Type → Type → ℕ → Type
  | 0, Tt, _, _ => Tt
  | n + 1, Tt, Vt, bt => LoopState E O n (Ts n Tt (Vt × E × O))
      (CompView (V n) (ι (n + 1)) (A (n + 1)) Vt bt) (b n)

variable {Ts}

/-- The simulator of a loop: the simulator of each round for the distinguisher that runs the
simulator of what follows, down to the simulator of the tail. -/
def loopSimulator
    (simS : ∀ (i : ℕ) (S' O' : Type), UniformQuery (X (i + 1)) (ι (i + 1)) (A (i + 1)) (nq (i + 1))
      S' O' → UniformQuery (X i) (ι i) (A i) (nq i) (Ts i S' O')
        (V i × ((Fin (nq (i + 1)) → ι (i + 1)) × (Fin (nq (i + 1)) → A (i + 1))) × O'))
    (selS : ∀ i, Fin (b i) → Fin (nq i)) :
    (n : ℕ) → {Tt Vt : Type} → {bt : ℕ} → (Fin bt → Fin (nq n)) →
      UniformQuery (X n) (ι n) (A n) (nq n) Tt (Vt × ((Fin t → ι') × (Fin t → U)) × O) →
      UniformQuery (X 0) (ι 0) (A 0) (nq 0)
        (LoopState ι A V b Ts ((Fin t → ι') × (Fin t → U)) O n Tt Vt bt)
        (LoopView ι A V b n Vt bt × ((Fin t → ι') × (Fin t → U)) × O)
  | 0, _, _, _, _, simT => simT
  | n + 1, _, _, _, selT, simT => loopSimulator simS selS n (selS n) ((simS n _ _ simT).comp selT)

variable [∀ i, HasUniformChallenges (p i)] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Rn i)] [SampleableType ι']

/-- **Zero knowledge of a loop.** Take `n` rounds and a tail. Suppose that on valid fresh inputs
the observed run of the tail is honest-verifier zero-knowledge at level `n`, and that of each
round `i < n` is so for every distinguisher that makes `nq (i + 1)` queries, with a simulator that
makes `nq i` queries. Suppose that each of these rounds has fresh output, maps valid inputs to
valid outputs, and that its observation records its output word. Then the observed run of the loop
is honest-verifier zero-knowledge on valid fresh inputs, with the sum of the errors. -/
theorem repeatUp_hvzk
    (body : ∀ i, X i → Choreo .oracle (.base (OracleSlot.word (ι i) (A i)).bundle)
      (OracleSlot.word (ι (i + 1)) (A (i + 1))).bundle (Msg i × Rn i) (Msg (i + 1) × Rn (i + 1))
      (X (i + 1)) (p i))
    (obs : ∀ i, Observation (X i) (ι i) (A i) (p i) (V i) (b i) (ι (i + 1)) (A (i + 1)))
    (enc : ∀ i, Msg i × Rn i → ι i → A i) (valid : ∀ i, X i → Msg i → Prop)
    (simS : ∀ (i : ℕ) (S' O' : Type), UniformQuery (X (i + 1)) (ι (i + 1)) (A (i + 1)) (nq (i + 1))
      S' O' → UniformQuery (X i) (ι i) (A i) (nq i) (Ts i S' O')
        (V i × ((Fin (nq (i + 1)) → ι (i + 1)) × (Fin (nq (i + 1)) → A (i + 1))) × O'))
    (selS : ∀ i, Fin (b i) → Fin (nq i))
    (ζ : ℕ → ℝ) (ansT : X' → U → A') (D : UniformQuery X' ι' A' t S O) :
    ∀ (n : ℕ) {q : OracleProtocolSpec} [HasUniformChallenges q] {Tt Vt : Type} {bt : ℕ}
      (tail : X n → Choreo .oracle (.base (OracleSlot.word (ι n) (A n)).bundle)
        Out (Msg n × Rn n) W' X' q)
      (obsT : Observation (X n) (ι n) (A n) q Vt bt ι' U) (ζt : ℝ)
      (simT : UniformQuery (X n) (ι n) (A n) (nq n) Tt (Vt × ((Fin t → ι') × (Fin t → U)) × O))
      (selT : Fin bt → Fin (nq n)),
      (∀ i < n, ∀ (S' O' : Type)
        (D' : UniformQuery (X (i + 1)) (ι (i + 1)) (A (i + 1)) (nq (i + 1)) S' O') (x : X i)
        (f : Msg i), valid i x f →
        HVZKOn (scriptExecution (body i) (obs i) fun _ u ↦ u) D' (simS i S' O' D') (selS i) x
          (freshInput (enc i) f) (ζ i)) →
      (∀ i < n, ∀ x,
        (scriptExecution (body i) (obs i) fun _ u ↦ u).HasFreshOutput (enc (i + 1)) x) →
      (∀ i < n, ∀ x f, valid i x f → ∀ rnd,
        ∀ e ∈ support ((scriptExecution (body i) (obs i) fun _ u ↦ u).run x (enc i (f, rnd))
          (f, rnd)), valid (i + 1) e.stmt e.wit.1) →
      (∀ i < n, ∀ x y tr, ((body i x).evalClaim y tr).2 = fun j ↦ (obs i x y tr).2.2 j) →
      (∀ x f, valid n x f →
        HVZKOn (scriptExecution tail obsT ansT) D simT selT x (freshInput (enc n) f) ζt) →
      ∀ x f, valid 0 x f →
        HVZKOn (scriptExecution (repeatUp (m := .oracle) (T := X)
            (B := fun i ↦ (OracleSlot.word (ι i) (A i)).bundle)
              (W := fun i ↦ Msg i × Rn i) (p := p) n
            (fun i ↦ body i) tail)
          (loopObservation body obs n obsT) ansT) D (loopSimulator simS selS n selT simT)
          (loopSel selS n selT) x (freshInput (enc 0) f) (loopError ζ n ζt)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_tail => h_tail
  | n + 1, q, _, Tt, Vt, bt, tail, obsT, ζt, simT, selT, h_zk, h_run, h_valid, h_claim, h_tail => by
    have h_last : ∀ x f, valid n x f →
        HVZKOn (scriptExecution (fun x ↦ (body n x).bind tail) ((obs n).comp (body n) obsT) ansT)
          D ((simS n _ _ simT).comp selT) (selS n) x (freshInput (enc n) f) (ζ n + ζt) := by
      intro x f h_x
      rw [scriptExecution_bind (body n) tail (obs n) (fun _ u ↦ u) obsT ansT
        (h_claim n (Nat.lt_succ_self n))]
      exact HVZKOn.comp_of_hasFreshOutput (h_zk n (Nat.lt_succ_self n) _ _ simT x f h_x)
        (h_run n (Nat.lt_succ_self n) x) rfl (h_valid n (Nat.lt_succ_self n) x f h_x) h_tail
    exact repeatUp_hvzk body obs enc valid simS selS ζ ansT D n
      (fun x ↦ (body n x).bind tail) ((obs n).comp (body n) obsT) (ζ n + ζt) _ (selS n)
      (fun i h_i ↦ h_zk i (Nat.lt_succ_of_lt h_i)) (fun i h_i ↦ h_run i (Nat.lt_succ_of_lt h_i))
      (fun i h_i ↦ h_valid i (Nat.lt_succ_of_lt h_i))
      (fun i h_i ↦ h_claim i (Nat.lt_succ_of_lt h_i)) h_last

end Loop

end Interactive.UniformQueryZK
