/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.UniformQueryZK.VerifierView
public import ArkLib.Interactive.Choreo.CompileTranscript

/-! # What the verifier of a script reads

This file describes the queries of the verifier that the framework compiles from a script whose
input is one word, by properties that compose along `Choreo.bind` and `Choreo.repeatUp`.

The aim is `Observation.isFaithful_of_covered`. An observation is faithful if it determines the
view of the verifier. To decode the view, build from the observation a fake input word and a fake
transcript: the public messages are those of the real run, and each word has the recorded values
at the recorded positions. The decoded view is the view of the verifier on this fake run. It is
the view of the real run when the fake run agrees with the real one wherever the verifier reads,
and `Covered s RA` says that the agreement `RA` is enough for that.

The properties are stated for the verifier run inside any bundle of oracles, with a route to its
input word and a map to its oracle messages. This is the form in which the verifier of a part
appears in the verifier of a composition.

## Main definitions

* `ReadsAt`: the verifier reads only its input word, at given positions.
* `Relay`, `Passes`: the verifier makes no query, and the output word is read through the input
  word.
* `OutMsg`: the output word is an oracle message of the transcript.
* `Covered`: an agreement between two runs that covers the reads of the verifier.
* `loopAgree`: the agreement for a loop.

## Main statements

* `ReadsAt.bind`, `ReadsAt.repeatUp`, `OutMsg.bind`, `OutMsg.repeatUp`: the reads and the output
  word of a composition and of a loop.
* `Covered.bind`, `Covered.bind_passes`, `Covered.repeatUp`: coverage of a composition and of a
  loop.
* `Observation.isFaithful_of_covered`: an observation from which a covering fake run can be
  computed is faithful.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp OracleSpec

section ReadSpecs

variable {X ι A ι₂ A₂ : Type} {p p₁ p₂ : OracleProtocolSpec} {Out : OracleBundle}
  {P Q R X₂ X₃ : Type}

/-- The verifier of `s` reads only its input word, and only at the positions `Z` of the
transcript: each of its queries is one that the route to the input word makes for a position in
`Z tr`. The statement is for every bundle `FullB` of oracles in which the script may run. -/
def ReadsAt (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p)
    (Z : OracleTranscript p → List ι) : Prop :=
  ∀ (FullB : OracleBundle) (x : X) (tr : OracleTranscript p)
    (route : OracleMap FullB (OracleSlot.word ι A).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data),
    ∀ e ∈ VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
      ((s x).toPublic.compile (toView p tr) route msgs),
      ∃ z ∈ Z tr, e ∈ (loggedRun (FullB.answer D) (route.impl z)).2

/-- The verifier of `s` makes no query, and a query to the output word of `s` makes the queries of
the same query to its input word. The scripts that only change the claim are relays, and so are
those whose output word is computed from the input word position by position. -/
def Relay (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
    (OracleSlot.word ι A₂).bundle P Q X₂ p) :
    Prop :=
  ∀ (FullB : OracleBundle) (x : X) (tr : OracleTranscript p)
    (route : OracleMap FullB (OracleSlot.word ι A).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data),
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
        ((s x).toPublic.compile (toView p tr) route msgs) = [] ∧
      ∀ z : ι, (loggedRun (FullB.answer D)
          (((s x).toPublic.leafRoute (toView p tr) route msgs D).impl z)).2 =
        (loggedRun (FullB.answer D) (route.impl z)).2

/-- The output word of `s` is the function `out` of the transcript, and it is reached through
the oracle messages alone: the route to it is a lift when the map to the oracle messages is, and
on data that holds the oracle messages of a transcript `tr'` it gives `out tr'`. -/
def OutMsg (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p)
    (out : OracleTranscript p → Out.Data) : Prop :=
  ∀ (FullB : OracleBundle) (x : X) (tr : OracleTranscript p)
    (route : OracleMap FullB (OracleSlot.word ι A).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data),
    (msgs.IsLift → ((s x).toPublic.leafRoute (toView p tr) route msgs D).IsLift) ∧
      ∀ (D'' : FullB.Data) (tr' : OracleTranscript p), Public.MsgsAt tr tr' msgs D'' →
        ((s x).toPublic.leafRoute (toView p tr) route msgs D).f D'' = out tr'

/-- The agreement `RA` covers the reads of the verifier of `s`. Let the oracle data `D` hold an
input word and the oracle messages of a transcript `tr`, and let `D'` hold another input word and
the oracle messages of a transcript `tr'` with the same view. If the two input words and the two
transcripts are related by `RA`, then `D'` answers every query of the verifier on `D` as `D`
does. -/
def Covered (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p)
    (RA : (ι → A) → (ι → A) → OracleTranscript p → OracleTranscript p → Prop) : Prop :=
  ∀ (FullB : OracleBundle) (x : X) (tr tr' : OracleTranscript p)
    (route : OracleMap FullB (OracleSlot.word ι A).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D D' : FullB.Data),
    route.IsLift → msgs.IsLift → Public.MsgsAt tr tr msgs D → Public.MsgsAt tr tr' msgs D' →
    RA (route.f D) (route.f D') tr tr' →
    ∀ e ∈ VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
      ((s x).toPublic.compile (toView p tr) route msgs), FullB.answer D' e.1 = e.2

/-- A relay in front of a script reads what the script reads. -/
theorem ReadsAt.bind
    {s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι A₂).bundle P Q X₂ p₁}
    {s₂ : X₂ → Choreo .oracle (.base (OracleSlot.word ι A₂).bundle) Out Q R X₃ p₂}
    {Z₂ : OracleTranscript p₂ → List ι} (h₁ : Relay s₁) (h₂ : ReadsAt s₂ Z₂) :
    ReadsAt (fun x ↦ (s₁ x).bind s₂)
      (fun tr ↦ Z₂ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).2) := by
  intro FullB x tr route msgs D e h_e
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  obtain ⟨m₁, m₂, -, -, h⟩ := mem_traceOn_bind (s₁ x) s₂ tr₁ tr₂ route msgs
  rcases (h D).1 e h_e with h_e₁ | ⟨mid, h_e₂⟩
  · rw [(h₁ FullB x tr₁ route m₁ D).1] at h_e₁
    simp at h_e₁
  · obtain ⟨z, h_z, h_ez⟩ := h₂ FullB mid tr₂ _ m₂ D e h_e₂
    rw [(h₁ FullB x tr₁ route m₁ D).2 z] at h_ez
    exact ⟨z, by simpa only [Generic.Transcript.split_append] using h_z, h_ez⟩

/-- The output word of a composition is that of its second script. -/
theorem OutMsg.bind
    {s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι₂ A₂).bundle P Q X₂ p₁}
    {s₂ : X₂ → Choreo .oracle (.base (OracleSlot.word ι₂ A₂).bundle) Out Q R X₃ p₂}
    {out₂ : OracleTranscript p₂ → Out.Data} (h₂ : OutMsg s₂ out₂) :
    OutMsg (fun x ↦ (s₁ x).bind s₂)
      (fun tr ↦ out₂ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).2) := by
  intro FullB x tr route msgs D
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  obtain ⟨m₁, m₂, h_l, h_m, h⟩ := mem_traceOn_bind (s₁ x) s₂ tr₁ tr₂ route msgs
  obtain ⟨mid, h_leaf⟩ := (h D).2
  rw [h_leaf]
  have h_o := h₂ FullB mid tr₂ ((s₁ x).toPublic.leafRoute (toView p₁ tr₁) route m₁ D) m₂ D
  refine ⟨fun hl ↦ h_o.1 (h_l hl).2, fun D'' tr' h_tr' ↦ ?_⟩
  obtain ⟨tr₁', tr₂', rfl⟩ :
      ∃ tr₁' tr₂', tr' = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂' :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr').symm⟩
  simp only [Generic.Transcript.split_append]
  exact h_o.2 D'' tr₂' (h_m D'' tr₁' tr₂' h_tr').2

/-- **Coverage of a composition.** Let the first script read its input word at the positions
`Z₁` and have the output word `out₁`. The reads of the composition are covered when the input
words agree on `Z₁` and the agreement of the second script holds of the two output words. -/
theorem Covered.bind
    {s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι₂ A₂).bundle P Q X₂ p₁}
    {s₂ : X₂ → Choreo .oracle (.base (OracleSlot.word ι₂ A₂).bundle) Out Q R X₃ p₂}
    {Z₁ : OracleTranscript p₁ → List ι} {out₁ : OracleTranscript p₁ → ι₂ → A₂}
    {RA₂ : (ι₂ → A₂) → (ι₂ → A₂) → OracleTranscript p₂ → OracleTranscript p₂ → Prop}
    (h_r : ReadsAt s₁ Z₁) (h_o : OutMsg s₁ out₁) (h_c : Covered s₂ RA₂) :
    Covered (fun x ↦ (s₁ x).bind s₂) (fun y y' tr tr' ↦
      (∀ z ∈ Z₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).1, y' z = y z) ∧
        RA₂ (out₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).1)
          (out₁ (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr').1)
          (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).2
          (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr').2) := by
  intro FullB x tr tr' route msgs D D' h_route h_msgs h_D h_D' h_RA e h_e
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  obtain ⟨tr₁', tr₂', rfl⟩ :
      ∃ tr₁' tr₂', tr' = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂' :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr').symm⟩
  simp only [Generic.Transcript.split_append] at h_RA
  obtain ⟨m₁, m₂, h_l, h_m, h⟩ := mem_traceOn_bind (s₁ x) s₂ tr₁ tr₂ route msgs
  rcases (h D).1 e h_e with h_e₁ | ⟨mid, h_e₂⟩
  · obtain ⟨z, h_z, h_ez⟩ := h_r FullB x tr₁ route m₁ D e h_e₁
    exact h_route.coveredAt (q := z) (h_RA.1 z h_z) e h_ez
  · have h_leaf := h_o FullB x tr₁ route m₁ D
    refine h_c FullB mid tr₂ tr₂' _ m₂ D D' (h_leaf.1 (h_l h_msgs).1) (h_l h_msgs).2
      (h_m D tr₁ tr₂ h_D).2 (h_m D' tr₁' tr₂' h_D').2 ?_ e h_e₂
    rw [h_leaf.2 D tr₁ (h_m D tr₁ tr₂ h_D).1, h_leaf.2 D' tr₁' (h_m D' tr₁' tr₂' h_D').1]
    exact h_RA.2

/-- The verifier of `s` makes no query, and the output word of `s` is its input word. -/
def Passes (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
    (OracleSlot.word ι A).bundle P Q X₂ p) :
    Prop :=
  ∀ (FullB : OracleBundle) (x : X) (tr : OracleTranscript p)
    (route : OracleMap FullB (OracleSlot.word ι A).bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data),
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
        ((s x).toPublic.compile (toView p tr) route msgs) = [] ∧
      (s x).toPublic.leafRoute (toView p tr) route msgs D = route

/-- Coverage of a script that follows one whose output word is its input word. -/
theorem Covered.bind_passes
    {s₁ : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι A).bundle P Q X₂ p₁}
    {s₂ : X₂ → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out Q R X₃ p₂}
    {RA₂ : (ι → A) → (ι → A) → OracleTranscript p₂ → OracleTranscript p₂ → Prop}
    (h_p : Passes s₁) (h_c : Covered s₂ RA₂) :
    Covered (fun x ↦ (s₁ x).bind s₂) (fun y y' tr tr' ↦
      RA₂ y y' (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr).2
        (Generic.Transcript.split p₁ (fun _ ↦ p₂) tr').2) := by
  intro FullB x tr tr' route msgs D D' h_route h_msgs h_D h_D' h_RA e h_e
  obtain ⟨tr₁, tr₂, rfl⟩ : ∃ tr₁ tr₂, tr = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂ :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  obtain ⟨tr₁', tr₂', rfl⟩ :
      ∃ tr₁' tr₂', tr' = Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂' :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr').symm⟩
  simp only [Generic.Transcript.split_append] at h_RA
  obtain ⟨m₁, m₂, h_l, h_m, h⟩ := mem_traceOn_bind (s₁ x) s₂ tr₁ tr₂ route msgs
  rcases (h D).1 e h_e with h_e₁ | ⟨mid, h_e₂⟩
  · rw [(h_p FullB x tr₁ route m₁ D).1] at h_e₁
    simp at h_e₁
  · rw [(h_p FullB x tr₁ route m₁ D).2] at h_e₂
    exact h_c FullB mid tr₂ tr₂' route m₂ D D' h_route (h_l h_msgs).2 (h_m D tr₁ tr₂ h_D).2
      (h_m D' tr₁' tr₂' h_D').2 h_RA e h_e₂

section Loop

variable {T W : ℕ → Type} {q : ℕ → OracleProtocolSpec} {R' StmtOut : Type}

/-- A loop of relays in front of a tail reads what the tail reads. -/
theorem ReadsAt.repeatUp : ∀ (n : ℕ) {pt : OracleProtocolSpec}
    (body : (i : Fin n) → T i → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι A).bundle (W i) (W (i + 1)) (T (i + 1)) (q i))
    (tail : T n → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out (W n) R' StmtOut pt)
    (Z : OracleTranscript pt → List ι), (∀ i, Relay (body i)) → ReadsAt tail Z →
    ReadsAt (Choreo.repeatUp (m := .oracle) (T := T) (B := fun _ ↦ (OracleSlot.word ι A).bundle)
      (W := W) (p := q) n body tail)
      (fun tr ↦ Z (repeatSplit (m := .oracle) (p := q) n tr).2)
  | 0, _, _, _, _, _, h_t => h_t
  | n + 1, _, body, tail, _, h_b, h_t =>
      ReadsAt.repeatUp n (fun i ↦ body i.castSucc) (fun x ↦ (body (Fin.last n) x).bind tail) _
        (fun i ↦ h_b i.castSucc) (ReadsAt.bind (h_b (Fin.last n)) h_t)

/-- The output oracles of a loop are those of its tail. -/
theorem OutMsg.repeatUp : ∀ (n : ℕ) {pt : OracleProtocolSpec}
    (body : (i : Fin n) → T i → Choreo .oracle (.base (OracleSlot.word ι A).bundle)
      (OracleSlot.word ι A).bundle (W i) (W (i + 1)) (T (i + 1)) (q i))
    (tail : T n → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out (W n) R' StmtOut pt)
    (out : OracleTranscript pt → Out.Data), OutMsg tail out →
    OutMsg (Choreo.repeatUp (m := .oracle) (T := T) (B := fun _ ↦ (OracleSlot.word ι A).bundle)
      (W := W) (p := q) n body tail)
      (fun tr ↦ out (repeatSplit (m := .oracle) (p := q) n tr).2)
  | 0, _, _, _, _, h_t => h_t
  | n + 1, _, body, tail, _, h_t =>
      OutMsg.repeatUp n (fun i ↦ body i.castSucc) (fun x ↦ (body (Fin.last n) x).bind tail) _
        (OutMsg.bind h_t)

end Loop

section OuterLoop

variable {ιL AL T W : ℕ → Type} {q : ℕ → OracleProtocolSpec} {R' StmtOut : Type}

/-- The agreement that a loop needs: at each round, agreement at the positions that the round
reads, then the agreement of what follows on the output words. -/
def loopAgree (Z : ∀ i, OracleTranscript (q i) → List (ιL i))
    (out : ∀ i, OracleTranscript (q i) → ιL (i + 1) → AL (i + 1)) :
    (n : ℕ) → {pt : OracleProtocolSpec} →
    ((ιL n → AL n) → (ιL n → AL n) → OracleTranscript pt → OracleTranscript pt → Prop) →
    (ιL 0 → AL 0) → (ιL 0 → AL 0) → OracleTranscript (repeatProtocolSpec q n pt) →
      OracleTranscript (repeatProtocolSpec q n pt) → Prop
  | 0, _, RA => RA
  | n + 1, pt, RA => loopAgree Z out n (fun y y' tr tr' ↦
      (∀ z ∈ Z n (Generic.Transcript.split (q n) (fun _ ↦ pt) tr).1, y' z = y z) ∧
        RA (out n (Generic.Transcript.split (q n) (fun _ ↦ pt) tr).1)
          (out n (Generic.Transcript.split (q n) (fun _ ↦ pt) tr').1)
          (Generic.Transcript.split (q n) (fun _ ↦ pt) tr).2
          (Generic.Transcript.split (q n) (fun _ ↦ pt) tr').2)

/-- **Coverage of a loop.** If round `i` reads its input word at the positions `Z i` and has the
output word `out i`, and `RA` covers the reads of the tail, then `loopAgree Z out n RA` covers
the reads of the loop. -/
theorem Covered.repeatUp (Z : ∀ i, OracleTranscript (q i) → List (ιL i))
    (out : ∀ i, OracleTranscript (q i) → ιL (i + 1) → AL (i + 1)) :
    ∀ (n : ℕ) {pt : OracleProtocolSpec}
    (body : (i : Fin n) → T i → Choreo .oracle (.base (OracleSlot.word (ιL i) (AL i)).bundle)
      (OracleSlot.word (ιL (i + 1)) (AL (i + 1))).bundle (W i) (W (i + 1)) (T (i + 1)) (q i))
    (tail : T n → Choreo .oracle (.base (OracleSlot.word (ιL n) (AL n)).bundle)
      Out (W n) R' StmtOut pt)
    (RA : (ιL n → AL n) → (ιL n → AL n) → OracleTranscript pt → OracleTranscript pt → Prop),
    (∀ i : Fin n, ReadsAt (body i) (Z i)) → (∀ i : Fin n, OutMsg (body i) (out i)) →
    Covered tail RA →
    Covered (Choreo.repeatUp (m := .oracle) (T := T)
      (B := fun i ↦ (OracleSlot.word (ιL i) (AL i)).bundle) (W := W) (p := q) n body tail)
      (loopAgree Z out n RA)
  | 0, _, _, _, _, _, _, h_t => h_t
  | n + 1, _, body, tail, _, h_r, h_o, h_t =>
      Covered.repeatUp Z out n (fun i ↦ body i.castSucc)
        (fun x ↦ (body (Fin.last n) x).bind tail) _ (fun i ↦ h_r i.castSucc)
        (fun i ↦ h_o i.castSucc) (Covered.bind (h_r (Fin.last n)) (h_o (Fin.last n)) h_t)

end OuterLoop

section Faithful

variable {V : Type} {b : ℕ} {U : Type}

/-- **Faithfulness from a fake run.** Let `RA` cover the reads of the verifier of `s`. Suppose
that from what is observed of a run one can compute a fake input word and a fake transcript, with
the view of the real transcript, that are related to the real ones by `RA`. Then the observation
is faithful: the view of the verifier in the real run is its view on the fake word and the fake
transcript. -/
theorem Observation.isFaithful_of_covered
    {s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p}
    {RA : (ι → A) → (ι → A) → OracleTranscript p → OracleTranscript p → Prop}
    (h_c : Covered s RA) (obs : Observation X ι A p V b ι₂ U)
    (fakeIn : X → V → (Fin b → ι) → (Fin b → A) → ι → A)
    (fakeTr : X → V → (Fin b → ι) → (Fin b → A) → OracleTranscript p)
    (h_v : ∀ x y tr, toView p tr =
      toView p (fakeTr x (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)))
    (h_RA : ∀ x y tr, RA y
      (fakeIn x (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)) tr
      (fakeTr x (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i))) :
    obs.IsFaithful s (fun x v Q ans ↦
      ⟨toView p (fakeTr x v Q ans), verifierLog s x (fakeIn x v Q ans) (fakeTr x v Q ans)⟩) := by
  intro x y tr
  simp only [verifierLog_eq_traceOn]
  refine oracleView_eq_of_cover (s x).toPublic y _ tr _ (h_v x y tr) fun X' h_X' e h_e ↦ ?_
  exact h_c _ x tr _ (OracleMap.fst _ _) (OracleMap.snd _ _) (y, viewMessages p tr) (_, X')
    (OracleMap.isLift_fst _ _) (OracleMap.isLift_snd _ _) rfl h_X' (h_RA x y tr) e h_e

end Faithful

end ReadSpecs

end Interactive.UniformQueryZK
