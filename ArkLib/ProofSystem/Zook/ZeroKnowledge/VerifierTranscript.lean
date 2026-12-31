/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.OracleLift
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.VerifierCompose

/-! # The verifier of a composed script on a joined transcript

`VerifierCompose.lean` computes the queries and the leaf route of the verifier of `s₁.bindPath s₂`
on a view `v` of the appended protocol, in terms of the two parts of `v`. In a run, `v` is the
view of a joined transcript `append tr₁ tr₂`, and its parts are the views of `tr₁` and of `tr₂`
only by a proof. This file restates the laws at the views of `tr₁` and `tr₂`
(`Choreo.Public.compile_bind_transcript`, `Choreo.mem_traceOn_bind`). The maps to the oracle
messages of the two parts are given by an existence statement, with the two facts that a proof
needs of them: they are lifts, and they read the oracle messages of the parts.

The file also shows that the view of the verifier of a script, with the log of its queries, does
not change when the oracles change at positions that the verifier does not read
(`oracleView_eq_of_cover`).

This file is not specific to ZOOK. It is here until the interaction layer has a place for it.

## Main definitions

* `Choreo.Public.viewData`: the view of a transcript with its oracle messages.
* `Choreo.Public.MsgsAt`: a map reads the oracle messages of a transcript.

## Main statements

* `Choreo.Public.compile_bind_transcript`: the queries and the leaf route of the verifier of a
  composition on a joined transcript.
* `Choreo.mem_traceOn_bind`: the same for `Choreo.bind`, by membership.
* `toView_append_congr`, `toView_repeatJoin_congr`: the view of a joined transcript and of the
  transcript of a loop depend only on the views of the parts.
* `oracleView_eq_of_cover`: the view of the verifier depends on the oracles only where it reads
  them.
-/

@[expose] public section

namespace Interactive

open Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens

namespace Choreo

namespace Public

variable {FullB Out : OracleBundle} {StmtOut : Type}

section Transcripts

variable {Mid : OracleBundle} {StmtMid : Type} {c : OracleScope}
  {p₁ p₂ : OracleProtocolSpec}

/-- The view of a full transcript with its oracle messages. -/
abbrev viewData (p : OracleProtocolSpec) (tr : OracleTranscript p) :
    (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data :=
  ⟨toView p tr, viewMessages p tr⟩

/-- On the data `D`, the map `msgs` gives the oracle messages of the transcript `tr'`, at the view
of `tr`. With `tr' = tr` it says that `msgs` reads the oracle messages of `tr` itself. The two
sides are paired with their views, because the view of `tr'` is the view of `tr` only by a
proof. -/
def MsgsAt {p : OracleProtocolSpec} (tr tr' : OracleTranscript p)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data) : Prop :=
  (⟨toView p tr, msgs.f D⟩ : (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data) =
    viewData p tr'

/-- The views of the two parts of a view, each with a map to its oracle messages. -/
abbrev SplitMaps (FullB : OracleBundle) (p₁ p₂ : OracleProtocolSpec) : Type :=
  ((v₁ : ViewTranscript p₁) × OracleMap FullB (oracleMessageBundle p₁ v₁.path)) ×
    ((v₂ : ViewTranscript p₂) × OracleMap FullB (oracleMessageBundle p₂ v₂.path))

/-- The two parts of a view of an appended protocol, with the maps to their oracle messages
`prefixMsgs` and `suffixMsgs`. -/
def splitMaps (v : ViewTranscript (p₁.append fun _ ↦ p₂))
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append fun _ ↦ p₂) v.path)) :
    SplitMaps FullB p₁ p₂ :=
  (⟨(Generic.Transcript.split p₁ (fun _ ↦ p₂) v).1, prefixMsgs v msgs⟩,
    ⟨(Generic.Transcript.split p₁ (fun _ ↦ p₂) v).2, suffixMsgs v msgs⟩)

/-- On the view of a joined transcript, the two parts are the views of the two transcripts. -/
theorem exists_splitMaps (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂)
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append fun _ ↦ p₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)).path)) :
    ∃ m₁ m₂, splitMaps (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) msgs =
      (⟨toView p₁ tr₁, m₁⟩, ⟨toView p₂ tr₂, m₂⟩) := by
  have h := splitViewMessages_append p₁ (fun _ ↦ p₂) tr₁ tr₂
  have h₁ : (splitMaps (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) msgs).1.1 =
      toView p₁ tr₁ := congrArg (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ w.2.1.1) h
  have h₂ : (splitMaps (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) msgs).2.1 =
      toView p₂ tr₂ := congrArg (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ w.2.2.1) h
  generalize splitMaps (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) msgs = z
    at h₁ h₂
  obtain ⟨⟨v₁, m₁⟩, ⟨v₂, m₂⟩⟩ := z
  dsimp only at h₁ h₂
  subst h₁ h₂
  exact ⟨m₁, m₂, rfl⟩

/-- The queries of the verifier of a composition, from the two parts of a view: the right-hand
side of `traceOn_compile_bindPath`. -/
def bindTrace (s₁ : Public .oracle c Mid StmtMid p₁)
    (s₂ : StmtMid → Public .oracle (.base Mid) Out StmtOut p₂)
    (route : OracleMap FullB c.bundle) (D : FullB.Data) (z : SplitMaps FullB p₁ p₂) :
    QueryLog FullB.spec :=
  VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D (s₁.compile z.1.1 route z.1.2) ++
    if (VerifierComp.eval (c := .base FullB) D
        (s₁.compile z.1.1 route z.1.2)).1.all VerifierCheck.holds then
      VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
        ((s₂ (VerifierComp.eval (c := .base FullB) D (s₁.compile z.1.1 route z.1.2)).2).compile
          z.2.1 (s₁.leafRoute z.1.1 route z.1.2 D) z.2.2)
    else []

/-- The leaf route of a composition, from the two parts of a view: the right-hand side of
`leafRoute_bindPath`. -/
def bindLeaf (s₁ : Public .oracle c Mid StmtMid p₁)
    (s₂ : StmtMid → Public .oracle (.base Mid) Out StmtOut p₂)
    (route : OracleMap FullB c.bundle) (D : FullB.Data) (z : SplitMaps FullB p₁ p₂) :
    OracleMap FullB Out :=
  (s₂ (VerifierComp.eval (c := .base FullB) D (s₁.compile z.1.1 route z.1.2)).2).leafRoute
    z.2.1 (s₁.leafRoute z.1.1 route z.1.2 D) z.2.2 D

/-- **The verifier of a composition on a joined transcript.** On the view of
`append tr₁ tr₂` there are maps `m₁` and `m₂` to the oracle messages of `tr₁` and of `tr₂` such
that the verifier of the composition makes the queries of the verifier of `s₁` on the view of
`tr₁` with `m₁`, then those of the verifier of `s₂` on the view of `tr₂` with `m₂`, reaching its
input oracles through the leaf route of `s₁`. The maps are lifts if `msgs` is, and they read the
oracle messages of the parts of a transcript whenever `msgs` reads the oracle messages of that
transcript. -/
theorem compile_bind_transcript (s₁ : Public .oracle c Mid StmtMid p₁)
    (s₂ : StmtMid → Public .oracle (.base Mid) Out StmtOut p₂)
    (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append fun _ ↦ p₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)).path)) :
    ∃ (m₁ : OracleMap FullB (oracleMessageBundle p₁ (toView p₁ tr₁).path))
      (m₂ : OracleMap FullB (oracleMessageBundle p₂ (toView p₂ tr₂).path)),
      (msgs.IsLift → m₁.IsLift ∧ m₂.IsLift) ∧
      (∀ (D : FullB.Data) (tr₁' : OracleTranscript p₁) (tr₂' : OracleTranscript p₂),
        MsgsAt (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)
          (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂') msgs D →
        MsgsAt tr₁ tr₁' m₁ D ∧ MsgsAt tr₂ tr₂' m₂ D) ∧
      ∀ D : FullB.Data,
        VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
            ((s₁.bindPath fun _ ↦ s₂).compile
              (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs) =
          bindTrace s₁ s₂ route D (⟨toView p₁ tr₁, m₁⟩, ⟨toView p₂ tr₂, m₂⟩) ∧
        (s₁.bindPath fun _ ↦ s₂).leafRoute
            (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs D =
          bindLeaf s₁ s₂ route D (⟨toView p₁ tr₁, m₁⟩, ⟨toView p₂ tr₂, m₂⟩) := by
  obtain ⟨m₁, m₂, h_z⟩ := exists_splitMaps tr₁ tr₂ msgs
  refine ⟨m₁, m₂, fun h_l ↦ ?_, fun D tr₁' tr₂' h_m ↦ ?_, fun D ↦ ⟨?_, ?_⟩⟩
  · have h := isLift_splitOracleMessages p₁ (fun _ ↦ p₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂))
    have h₁ : (splitMaps _ msgs).1.2.IsLift := (OracleMap.isLift_fst _ _).comp (h.comp h_l)
    have h₂ : (splitMaps _ msgs).2.2.IsLift := (OracleMap.isLift_snd _ _).comp (h.comp h_l)
    rw [h_z] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have h_split : (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ (w.2.1, w.2.2))
        (splitViewMessages p₁ (fun _ ↦ p₂)
          (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) (msgs.f D)) =
        (fun z : SplitMaps FullB p₁ p₂ ↦
          ((⟨z.1.1, z.1.2.f D⟩ : (v : ViewTranscript p₁) × (oracleMessageBundle p₁ v.path).Data),
            (⟨z.2.1, z.2.2.f D⟩ :
              (v : ViewTranscript p₂) × (oracleMessageBundle p₂ v.path).Data)))
          (splitMaps _ msgs) := rfl
    rw [h_z] at h_split
    have h_app := congrArg (fun x : (v : ViewTranscript (p₁.append fun _ ↦ p₂)) ×
        (oracleMessageBundle (p₁.append fun _ ↦ p₂) v.path).Data ↦
      (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ (w.2.1, w.2.2))
        (splitViewMessages p₁ (fun _ ↦ p₂) x.1 x.2)) h_m
    dsimp only [viewData] at h_app
    rw [splitViewMessages_append] at h_app
    have h_eq := h_split.symm.trans h_app
    exact ⟨congrArg Prod.fst h_eq, congrArg Prod.snd h_eq⟩
  · have h := traceOn_compile_bindPath s₁ (fun _ ↦ s₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs D
    have h' : _ = bindTrace s₁ s₂ route D (splitMaps _ msgs) := h
    rw [h_z] at h'
    exact h'
  · have h := leafRoute_bindPath_aux s₁ Out StmtOut (fun _ ↦ p₂) (fun _ ↦ s₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs D
    have h' : _ = bindLeaf s₁ s₂ route D (splitMaps _ msgs) := h
    rw [h_z] at h'
    exact h'

end Transcripts

end Public

section Bind

variable {p₁ p₂ : OracleProtocolSpec} {Mid Out : OracleBundle} {P Q R X₂ X₃ : Type}

/-- **The verifier of `s₁.bind s₂` on a joined transcript.** Each query of the verifier of the
composition is a query of the verifier of `s₁` on the view of `tr₁`, or a query of the verifier
of `s₂` on the view of `tr₂`, for some statement, with its input oracles reached through the leaf
route of `s₁`. The leaf route of the composition is that of `s₂` through that of `s₁`. -/
theorem mem_traceOn_bind {In : OracleBundle} {FullB : OracleBundle}
    (s₁ : Choreo .oracle (.base In) Mid P Q X₂ p₁)
    (s₂ : X₂ → Choreo .oracle (.base Mid) Out Q R X₃ p₂)
    (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) (route : OracleMap FullB In)
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append fun _ ↦ p₂)
      (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)).path)) :
    ∃ (m₁ : OracleMap FullB (oracleMessageBundle p₁ (toView p₁ tr₁).path))
      (m₂ : OracleMap FullB (oracleMessageBundle p₂ (toView p₂ tr₂).path)),
      (msgs.IsLift → m₁.IsLift ∧ m₂.IsLift) ∧
      (∀ (D : FullB.Data) (tr₁' : OracleTranscript p₁) (tr₂' : OracleTranscript p₂),
        Public.MsgsAt (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)
          (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂') msgs D →
        Public.MsgsAt tr₁ tr₁' m₁ D ∧ Public.MsgsAt tr₂ tr₂' m₂ D) ∧
      ∀ D : FullB.Data,
        (∀ e ∈ VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
            ((s₁.bind s₂).toPublic.compile
              (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs),
          e ∈ VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
              (s₁.toPublic.compile (toView p₁ tr₁) route m₁) ∨
            ∃ mid, e ∈ VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
              ((s₂ mid).toPublic.compile (toView p₂ tr₂)
                (s₁.toPublic.leafRoute (toView p₁ tr₁) route m₁ D) m₂)) ∧
        ∃ mid, (s₁.bind s₂).toPublic.leafRoute
            (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂)) route msgs D =
          (s₂ mid).toPublic.leafRoute (toView p₂ tr₂)
            (s₁.toPublic.leafRoute (toView p₁ tr₁) route m₁ D) m₂ D := by
  rw [toPublic_bind]
  obtain ⟨m₁, m₂, h_l, h_m, h⟩ := Public.compile_bind_transcript (FullB := FullB) s₁.toPublic
    (fun mid ↦ (s₂ mid).toPublic) tr₁ tr₂ route msgs
  refine ⟨m₁, m₂, h_l, h_m, fun D ↦ ⟨fun e h_e ↦ ?_, _, (h D).2⟩⟩
  rw [(h D).1] at h_e
  simp only [Public.bindTrace, List.mem_append] at h_e
  rcases h_e with h_e | h_e
  · exact Or.inl h_e
  · split_ifs at h_e
    · exact Or.inr ⟨_, h_e⟩
    · simp at h_e

end Bind

end Choreo

open Choreo

section Views

variable {p p₁ p₂ : OracleProtocolSpec} {Out : OracleBundle}

/-- The view of a joined transcript depends only on the views of its parts. -/
theorem toView_append_congr {tr₁ tr₁' : OracleTranscript p₁} {tr₂ tr₂' : OracleTranscript p₂}
    (h₁ : toView p₁ tr₁ = toView p₁ tr₁') (h₂ : toView p₂ tr₂ = toView p₂ tr₂') :
    toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁ tr₂) =
      toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) tr₁' tr₂') := by
  have key : ∀ (t₁ : OracleTranscript p₁) (t₂ : OracleTranscript p₂),
      toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) t₁ t₂) =
        Generic.Transcript.append p₁ (fun _ ↦ p₂) (toView p₁ t₁) (toView p₂ t₂) := by
    intro t₁ t₂
    have h := splitViewMessages_append p₁ (fun _ ↦ p₂) t₁ t₂
    have e₁ : (Generic.Transcript.split p₁ (fun _ ↦ p₂)
        (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) t₁ t₂))).1 = toView p₁ t₁ :=
      congrArg (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ w.2.1.1) h
    have e₂ : (Generic.Transcript.split p₁ (fun _ ↦ p₂)
        (toView _ (Generic.Transcript.append p₁ (fun _ ↦ p₂) t₁ t₂))).2 = toView p₂ t₂ :=
      congrArg (fun w : SplitViewMessages p₁ fun _ ↦ p₂ ↦ w.2.2.1) h
    rw [← e₁, ← e₂]
    exact (Generic.Transcript.append_split _ _ _).symm
  rw [key, key, h₁, h₂]

/-- The view of a loop transcript depends only on the views of its parts. -/
theorem toView_repeatJoin_congr {q : ℕ → OracleProtocolSpec} : ∀ (n : ℕ) {pt : OracleProtocolSpec}
    (trs trs' : (i : Fin n) → OracleTranscript (q i)) (trq trq' : OracleTranscript pt),
    (∀ i : Fin n, toView (q i) (trs i) = toView (q i) (trs' i)) →
    toView pt trq = toView pt trq' →
    toView _ (repeatJoin (m := .oracle) (p := q) n trs trq) =
      toView _ (repeatJoin (m := .oracle) (p := q) n trs' trq')
  | 0, _, _, _, _, _, _, h => h
  | n + 1, _, trs, trs', _, _, h_s, h =>
      toView_repeatJoin_congr n (fun i ↦ trs i.castSucc) (fun i ↦ trs' i.castSucc) _ _
        (fun i ↦ h_s i.castSucc) (toView_append_congr (h_s (Fin.last n)) h)


/-- **The view of the verifier depends on the oracles only where it reads them.** Take two input
oracles and two transcripts with the same view. If the second input oracle and the oracle
messages of the second transcript answer every query of the verifier on the first as the first
do, the verifier has the same view and the same query log on both. -/
theorem oracleView_eq_of_cover {In : OracleBundle} {StmtOut : Type}
    (s : Public .oracle (.base In) Out StmtOut p) (y y' : In.Data) (tr tr' : OracleTranscript p)
    (h_v : toView p tr = toView p tr')
    (h_c : ∀ X' : (oracleMessageBundle p (toView p tr).path).Data,
      (⟨toView p tr, X'⟩ : (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data) =
        Public.viewData p tr' →
      ∀ e ∈ VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
        (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
        (y, viewMessages p tr)
        (s.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _)),
        (pathBundle In p (toView p tr).path).answer (y', X') e.1 = e.2) :
    (⟨toView p tr, VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
        (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
        (y, viewMessages p tr)
        (s.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _))⟩ : OracleView In p) =
      ⟨toView p tr', VerifierComp.traceOn (FullB := pathBundle In p (toView p tr').path)
        (c := .base (pathBundle In p (toView p tr').path)) (OracleMap.id _)
        (y', viewMessages p tr')
        (s.compile (toView p tr') (OracleMap.fst In _) (OracleMap.snd In _))⟩ := by
  have key : ∀ z' : (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data,
      toView p tr = z'.1 →
      (∀ X' : (oracleMessageBundle p (toView p tr).path).Data,
        (⟨toView p tr, X'⟩ : (v : ViewTranscript p) × (oracleMessageBundle p v.path).Data) = z' →
        ∀ e ∈ VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
          (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
          (y, viewMessages p tr)
          (s.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _)),
          (pathBundle In p (toView p tr).path).answer (y', X') e.1 = e.2) →
      (⟨toView p tr, VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
          (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
          (y, viewMessages p tr)
          (s.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _))⟩ :
          OracleView In p) =
        ⟨z'.1, VerifierComp.traceOn (FullB := pathBundle In p z'.1.path)
          (c := .base (pathBundle In p z'.1.path)) (OracleMap.id _) (y', z'.2)
          (s.compile z'.1 (OracleMap.fst In _) (OracleMap.snd In _))⟩ := by
    rintro ⟨v', X'⟩ h h_cov
    dsimp only at h
    subst h
    have h_t := (VerifierComp.traceOn_eq_of_cover
      (FullB := pathBundle In p (toView p tr).path)
      (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
      (y, viewMessages p tr) (y', X') _ (h_cov X' rfl)).1
    exact congrArg (Sigma.mk (toView p tr)) h_t.symm
  exact key (Public.viewData p tr') h_v h_c

end Views

end Interactive
