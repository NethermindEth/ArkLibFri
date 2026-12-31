/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.UniformQueryZK.Loop
public import ArkLib.Interactive.Security.UniformQueryZK.Reads

/-! # Fake runs from observations

`Observation.isFaithful_of_covered` decodes the view of a verifier from a fake input word and a
fake transcript that are computed from what is observed. This file builds the fake run of a loop
from fake runs of its rounds and of its tail, along `loopObservation`.

A word is faked by `wordOf`: it has the recorded values at the recorded positions and a default
value elsewhere. The fake run of a round takes its output word as an argument, because the
positions at which that word is read are recorded in the observation of what follows.

## Main definitions

* `wordOf`: a word from recorded positions and values.
* `FakeAgrees`, `RoundAgrees`: a fake run that agrees with the real run where the verifier reads.
* `compFake`, `loopFake`: the fake run of a composition and of a loop.

## Main statements

* `FakeAgrees.bind`, `FakeAgrees.repeatUp`: the fake run of a composition and of a loop agrees
  with the real run.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec

section Words

variable {ι A : Type} [DecidableEq ι] {n : ℕ}

/-- The word with the values `a` at the positions `Q`, and `dflt` elsewhere. -/
def wordOf (dflt : A) (Q : Fin n → ι) (a : Fin n → A) (z : ι) : A :=
  match (List.finRange n).find? (fun i ↦ Q i = z) with
  | some i => a i
  | none => dflt

/-- A word built from values of `y` agrees with `y` at the recorded positions. -/
theorem wordOf_apply (dflt : A) (Q : Fin n → ι) (y : ι → A) (i : Fin n) :
    wordOf dflt Q (fun j ↦ y (Q j)) (Q i) = y (Q i) := by
  unfold wordOf
  cases h : (List.finRange n).find? (fun j ↦ Q j = Q i) with
  | none =>
      have := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp at this
  | some j =>
      have := List.find?_some h
      simp only [decide_eq_true_eq] at this
      simp only [this]

end Words

section Fake

variable {p₁ p₂ : OracleProtocolSpec}

variable {X ι A V : Type} {b : ℕ} {ι₂ A₂ V₂ : Type} {b₂ : ℕ} {ι₃ U₂ : Type}
  {P Q R X₂ X₃ : Type} {Out : OracleBundle} {p : OracleProtocolSpec}

/-- The fake run `fk`, computed from what `obs` observes, has the view of the real transcript and
is related to the real run by `RA`. -/
def FakeAgrees (obs : Observation X ι A p V b ι₃ U₂)
    (fk : V → (Fin b → ι) → (Fin b → A) → (ι → A) × OracleTranscript p)
    (RA : (ι → A) → (ι → A) → OracleTranscript p → OracleTranscript p → Prop) : Prop :=
  ∀ x y tr,
    toView p tr = toView p
      (fk (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)).2 ∧
    RA y (fk (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)).1 tr
      (fk (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)).2

/-- The fake run `fkR` of a round, computed from what `obs₁` observes and from a fake output word
`g'`: it has the view of the real transcript, its input word agrees with the real one on the
positions `Z₁`, and its output word is `g'`. The last two clauses say that `out₁` is the output
word of the script and that the observation records it. -/
def RoundAgrees
    (s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι₂ A₂).bundle P Q X₂ p₁)
    (obs₁ : Observation X ι A p₁ V b ι₂ A₂)
    (fkR : V → (Fin b → ι) → (Fin b → A) → (ι₂ → A₂) → (ι → A) × OracleTranscript p₁)
    (Z₁ : OracleTranscript p₁ → List ι) (out₁ : OracleTranscript p₁ → ι₂ → A₂) : Prop :=
  ∀ x y tr g',
    toView p₁ tr = toView p₁
      (fkR (obs₁ x y tr).1 (obs₁ x y tr).2.1 (fun i ↦ y ((obs₁ x y tr).2.1 i)) g').2 ∧
    (∀ z ∈ Z₁ tr,
      (fkR (obs₁ x y tr).1 (obs₁ x y tr).2.1 (fun i ↦ y ((obs₁ x y tr).2.1 i)) g').1 z = y z) ∧
    out₁ (fkR (obs₁ x y tr).1 (obs₁ x y tr).2.1 (fun i ↦ y ((obs₁ x y tr).2.1 i)) g').2 = g' ∧
    out₁ tr = ((s₁ x).evalClaim y tr).2 ∧
    ((s₁ x).evalClaim y tr).2 = fun j ↦ (obs₁ x y tr).2.2 j

/-- The fake run of a round followed by a tail: the fake run of the tail, then the fake run of
the round whose output word is the fake input word of the tail. -/
def compFake
    (fkR : V → (Fin b → ι) → (Fin b → A) → (ι₂ → A₂) → (ι → A) × OracleTranscript p₁)
    (fkT : V₂ → (Fin b₂ → ι₂) → (Fin b₂ → A₂) → (ι₂ → A₂) × OracleTranscript p₂) :
    CompView V ι₂ A₂ V₂ b₂ → (Fin b → ι) → (Fin b → A) →
      (ι → A) × OracleTranscript (p₁.append fun _ ↦ p₂) :=
  fun v Q ans ↦
    ((fkR v.1 Q ans (fkT v.2.2 v.2.1.1 v.2.1.2).1).1,
      Generic.Transcript.append p₁ (fun _ ↦ p₂)
        (fkR v.1 Q ans (fkT v.2.2 v.2.1.1 v.2.1.2).1).2 (fkT v.2.2 v.2.1.1 v.2.1.2).2)

/-- The fake run of a round followed by a tail agrees with the real run as `Covered.bind`
needs. -/
theorem FakeAgrees.bind
    {s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι₂ A₂).bundle P Q X₂ p₁}
    {obs₁ : Observation X ι A p₁ V b ι₂ A₂} {obs₂ : Observation X₂ ι₂ A₂ p₂ V₂ b₂ ι₃ U₂}
    {fkR : V → (Fin b → ι) → (Fin b → A) → (ι₂ → A₂) → (ι → A) × OracleTranscript p₁}
    {fkT : V₂ → (Fin b₂ → ι₂) → (Fin b₂ → A₂) → (ι₂ → A₂) × OracleTranscript p₂}
    {Z₁ : OracleTranscript p₁ → List ι} {out₁ : OracleTranscript p₁ → ι₂ → A₂}
    {RA₂ : (ι₂ → A₂) → (ι₂ → A₂) → OracleTranscript p₂ → OracleTranscript p₂ → Prop}
    (h₁ : RoundAgrees s₁ obs₁ fkR Z₁ out₁) (h₂ : FakeAgrees obs₂ fkT RA₂) :
    FakeAgrees (obs₁.comp s₁ obs₂) (compFake fkR fkT)
      (fun y y' tr tr' ↦
        (∀ z ∈ Z₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).1, y' z = y z) ∧
          RA₂ (out₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).1)
            (out₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr').1)
            (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).2
            (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr').2) := by
  intro x y tr
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  simp only [Observation.comp, compFake, Generic.Transcript.split_append]
  obtain ⟨h_o, h_u⟩ := (h₁ x y tr₁ (out₁ tr₁)).2.2.2
  have h_u' : ∀ j, (obs₁ x y tr₁).2.2 j = ((s₁ x).evalClaim y tr₁).2 j :=
    fun j ↦ (congrFun h_u j).symm
  simp only [h_u']
  have h₂' := h₂ ((s₁ x).evalClaim y tr₁).1 ((s₁ x).evalClaim y tr₁).2 tr₂
  have h₁' := h₁ x y tr₁ (fkT (obs₂ ((s₁ x).evalClaim y tr₁).1 ((s₁ x).evalClaim y tr₁).2 tr₂).1
    (obs₂ ((s₁ x).evalClaim y tr₁).1 ((s₁ x).evalClaim y tr₁).2 tr₂).2.1 fun i ↦
      ((s₁ x).evalClaim y tr₁).2
        ((obs₂ ((s₁ x).evalClaim y tr₁).1 ((s₁ x).evalClaim y tr₁).2 tr₂).2.1 i)).1
  refine ⟨toView_append_congr h₁'.1 h₂'.1, h₁'.2.1, ?_⟩
  rw [h₁'.2.2.1, h_o]
  exact h₂'.2

section FakeLoop

variable {ιL AL T Msg Rn VL : ℕ → Type} {bL : ℕ → ℕ} {q : ℕ → OracleProtocolSpec}
  {R' StmtOut : Type}

/-- The fake run of a loop. -/
def loopFake
    (fkR : ∀ i, VL i → (Fin (bL i) → ιL i) → (Fin (bL i) → AL i) → (ιL (i + 1) → AL (i + 1)) →
      (ιL i → AL i) × OracleTranscript (q i)) :
    (n : ℕ) → {pt : OracleProtocolSpec} → {Vt : Type} → {bt : ℕ} →
    (Vt → (Fin bt → ιL n) → (Fin bt → AL n) → (ιL n → AL n) × OracleTranscript pt) →
    LoopView ιL AL VL bL n Vt bt → (Fin (loopQueries bL n bt) → ιL 0) →
      (Fin (loopQueries bL n bt) → AL 0) →
      (ιL 0 → AL 0) × OracleTranscript (repeatProtocolSpec q n pt)
  | 0, _, _, _, fkT => fkT
  | n + 1, _, _, _, fkT => loopFake fkR n (compFake (fkR n) fkT)

/-- **The fake run of a loop** agrees with the real run as `Covered.repeatUp` needs. -/
theorem FakeAgrees.repeatUp
    (obs : ∀ i, Observation (T i) (ιL i) (AL i) (q i) (VL i) (bL i) (ιL (i + 1)) (AL (i + 1)))
    (fkR : ∀ i, VL i → (Fin (bL i) → ιL i) → (Fin (bL i) → AL i) → (ιL (i + 1) → AL (i + 1)) →
      (ιL i → AL i) × OracleTranscript (q i))
    (Z : ∀ i, OracleTranscript (q i) → List (ιL i))
    (out : ∀ i, OracleTranscript (q i) → ιL (i + 1) → AL (i + 1))
    (body : ∀ i, T i → Choreo .oracle (.base (OracleSlot.word (ιL i) (AL i)).bundle)
      (OracleSlot.word (ιL (i + 1)) (AL (i + 1))).bundle (Msg i × Rn i) (Msg (i + 1) × Rn (i + 1))
      (T (i + 1)) (q i)) :
    ∀ (n : ℕ) {pt : OracleProtocolSpec} {Vt : Type} {bt : ℕ}
    (obsT : Observation (T n) (ιL n) (AL n) pt Vt bt ι₃ U₂)
    (fkT : Vt → (Fin bt → ιL n) → (Fin bt → AL n) → (ιL n → AL n) × OracleTranscript pt)
    (RA : (ιL n → AL n) → (ιL n → AL n) → OracleTranscript pt → OracleTranscript pt → Prop),
    (∀ i < n, RoundAgrees (body i) (obs i) (fkR i) (Z i) (out i)) → FakeAgrees obsT fkT RA →
    FakeAgrees (loopObservation body obs n obsT) (loopFake fkR n fkT) (loopAgree Z out n RA)
  | 0, _, _, _, _, _, _, _, h_t => h_t
  | n + 1, _, _, _, obsT, fkT, _, h_r, h_t =>
      FakeAgrees.repeatUp obs fkR Z out body n
        ((obs n).comp (body n) obsT) (compFake (fkR n) fkT) _
        (fun i h_i ↦ h_r i (Nat.lt_succ_of_lt h_i))
        (FakeAgrees.bind (h_r n (Nat.lt_succ_self n)) h_t)

end FakeLoop

end Fake

end Interactive.UniformQueryZK
