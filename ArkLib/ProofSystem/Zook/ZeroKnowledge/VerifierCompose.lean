/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Composition
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.VerifierView

/-! # The queries of the verifier of a composed script

The verifier that the framework compiles from `s₁.bindPath s₂` is one program. This file computes
its queries from those of the compiled verifiers of `s₁` and of `s₂`
(`Choreo.Public.traceOn_compile_bindPath`): the queries of `s₁`, then those of `s₂` if every check
of `s₁` holds. The second script reaches its input oracles, the output oracles of `s₁`, through
`Choreo.Public.leafRoute`.

`OracleVerifier.append` composes two verifiers in another way. Its output map answers a query to an
output oracle by running the queries of the first verifier again, so its query log is not that of
the compiled composition. The framework relates the two verifiers only on their decisions
(`Choreo.bindPath_oracleVerifier_agrees_append`).

Nothing here is specific to ZOOK. `ZeroKnowledge/VerifierTranscript.lean` restates the laws on
joined transcripts, and the view of the verifier of `zook` is computed from them
(`ZeroKnowledge/ZookView.lean`).

## Main definitions

* `Choreo.Public.leafRoute`: the route to the output oracles at the leaf of a script, on given
  oracle data.
* `Choreo.Public.prefixMsgs`, `Choreo.Public.suffixMsgs`: the oracle messages of the two parts of
  a view of an appended protocol.

## Main statements

* `OracleMap.ext'`, `OracleMap.comp_assoc`, `OracleMap.par_id_comp_pair`: equalities of oracle
  maps.
* `Choreo.VerifierComp.mapBundle_mapBundle`: moving a program along two maps.
* `Choreo.Public.compile_mapBundle`: the compiled verifier of a script moved along a map.
* `Choreo.Public.traceOn_compile_bindPath`: the queries of the verifier of a composition.
* `Choreo.Public.compile_comp`, `Choreo.VerifierComp.traceOn_eq_flatMap`: the compiled verifier
  along routes that go through a map, and its queries.
* `Choreo.Public.leafRoute_f`: the leaf route reaches the output oracle data.
* `Choreo.Public.leafRoute_mapBundle`, `Choreo.Public.leafRoute_bindPath`: the leaf route of a
  script moved along a map, and of a composition.
* `Choreo.Public.traceOn_compile_bindPath_parts`: the queries of the verifier of a composition,
  by the queries of the verifiers of its two parts on the split view and the routed data.
-/

@[expose] public section

namespace Interactive
open Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens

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

namespace Choreo

namespace VerifierComp

variable {c c' c'' : OracleScope} {α β : Type}

/-- Moving a verifier program along two oracle maps moves it along their composition. -/
theorem mapBundle_mapBundle (m : OracleMap c'.bundle c.bundle)
    (r : OracleMap c''.bundle c'.bundle) :
    (prog : VerifierComp c α) → (prog.mapBundle m).mapBundle r = prog.mapBundle (m.comp r)
  | .pure _ => rfl
  | .queryThen h q k => by
      simp only [mapBundle]
      rw [OracleMap.comp_assoc]
      exact congrArg _ (funext fun a ↦ mapBundle_mapBundle m r (k a))
  | .checkThen _ _ k => by
      simp only [mapBundle, mapBundle_mapBundle m r k]

/-- Moving a bind along an oracle map. -/
theorem mapBundle_bind (m : OracleMap c'.bundle c.bundle) (f : α → VerifierComp c β) :
    (prog : VerifierComp c α) →
    (prog.bind f).mapBundle m = (prog.mapBundle m).bind fun a ↦ (f a).mapBundle m
  | .pure _ => rfl
  | .queryThen h q k => by
      simp only [VerifierComp.bind, mapBundle]
      exact congrArg _ (funext fun a ↦ mapBundle_bind m f (k a))
  | .checkThen _ _ k => by
      simp only [VerifierComp.bind, mapBundle, mapBundle_bind m f k]

/-- The trace of a program along a map `φ`: each query of its trace on the data that `φ` gives
is replaced by the queries that `φ` makes to answer it. -/
theorem traceOn_eq_flatMap {FullB FullB' : OracleBundle} (φ : OracleMap FullB' FullB)
    (D : FullB'.Data) :
    (prog : VerifierComp (.base FullB) α) →
    traceOn φ D prog = (traceOn (OracleMap.id FullB) (φ.f D) prog).flatMap fun e ↦
      (loggedRun (FullB'.answer D) (φ.impl e.1)).2
  | .pure _ => rfl
  | .queryThen h q k => by
      simp only [traceOn, List.flatMap_append, OracleMap.comp_id, OracleMap.id_f]
      rw [traceOn_eq_flatMap φ D (k _)]
      congr 1
      have h_log := loggedRun_simulateQ (FullB'.answer D) φ.impl (FullB.answer (φ.f D))
        (φ.law D) (h.impl q)
      exact congrArg Prod.snd h_log
  | .checkThen _ ok k => by
      cases ok
      · rfl
      · simp only [traceOn, ite_true]
        exact traceOn_eq_flatMap φ D k

end VerifierComp

namespace Public

variable {FullB Out : OracleBundle} {StmtOut : Type}

/-- The statement of `compile_mapBundle` at each mode. -/
def CompileMapBundleProp (FullB Out : OracleBundle) (StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Public m c Out StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (c' : OracleScope) (m : OracleMap c'.bundle c.bundle) (v : ViewTranscript p)
        (route : OracleMap FullB c'.bundle)
        (msgs : OracleMap FullB (oracleMessageBundle p v.path)),
        (s.mapBundle m).compile v route msgs = s.compile v (m.comp route) msgs

/-- `compile_mapBundle` at each mode, by recursion on the script. -/
theorem compile_mapBundle_aux :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → (s : Public m c Out StmtOut p) →
    CompileMapBundleProp FullB Out StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ decision => fun _ m _ route _ ↦
      VerifierComp.mapBundle_mapBundle (c'' := .base FullB) m route decision
  | .oracle, _, _, .send _ k => fun c' m ⟨x, v⟩ route msgs ↦
      compile_mapBundle_aux (k x) c' m v route msgs
  | .oracle, c, _, .sendOracle X I k => fun c' m ⟨⟨⟩, v⟩ route msgs ↦ by
      have ih := compile_mapBundle_aux
        (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (.extend c' (OracleBundle.of X I)) (m.par (OracleMap.id (OracleBundle.of X I))) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs)
      rw [OracleMap.par_id_comp_pair] at ih
      exact ih
  | .oracle, _, _, .challenge _ k => fun c' m ⟨ch, v⟩ route msgs ↦
      compile_mapBundle_aux (k ch) c' m v route msgs
  | .oracle, _, _, .verifierRun prog k => fun c' m v route msgs ↦ by
      simp only [mapBundle, compile]
      rw [VerifierComp.mapBundle_mapBundle (c'' := .base FullB)]
      exact congrArg _ (funext fun a ↦ compile_mapBundle_aux (k a) c' m v route msgs)

/-- The compiled verifier of a script moved along an oracle map: the route goes through the
map. -/
theorem compile_mapBundle {c c' : OracleScope} {p : OracleProtocolSpec}
    (s : Public .oracle c Out StmtOut p) (m : OracleMap c'.bundle c.bundle)
    (v : ViewTranscript p) (route : OracleMap FullB c'.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) :
    (s.mapBundle m).compile v route msgs = s.compile v (m.comp route) msgs :=
  compile_mapBundle_aux s c' m v route msgs

/-! ### The trace of a composition -/

/-- The type of `leafRoute` at each mode. -/
def LeafRouteType (FullB : OracleBundle) (c : OracleScope) (Mid : OracleBundle) :
    (m : Mode) → m.Tree → Type
  | .plain, _ => PUnit
  | .oracle, p =>
      (v : ViewTranscript p) → OracleMap FullB c.bundle →
        OracleMap FullB (oracleMessageBundle p v.path) → FullB.Data → OracleMap FullB Mid

/-- The route to the output oracles at the leaf of a script, on the data `D`: the values that the
verifier computes on the way are those that `D` gives. -/
def leafRoute {Mid : OracleBundle} {StmtMid : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Public m c Mid StmtMid p → LeafRouteType FullB c Mid m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish outputOracles _ => fun _ route _ _ ↦ outputOracles.comp route
  | .oracle, _, _, .send _ k => fun ⟨x, v⟩ route msgs D ↦ leafRoute (k x) v route msgs D
  | .oracle, c, _, .sendOracle X I k => fun ⟨⟨⟩, v⟩ route msgs D ↦
      leafRoute (k (OracleMap.snd c.bundle (OracleBundle.of X I))) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) D
  | .oracle, _, _, .challenge _ k => fun ⟨ch, v⟩ route msgs D ↦ leafRoute (k ch) v route msgs D
  | .oracle, _, _, .verifierRun prog k => fun v route msgs D ↦
      leafRoute (k (prog.eval (route.f D)).2) v route msgs D

/-- The oracle messages of the prefix view, from those of a view of an appended protocol. -/
def prefixMsgs {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (v : ViewTranscript (p₁.append p₂))
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) :
    OracleMap FullB (oracleMessageBundle p₁ (Generic.Transcript.split p₁ p₂ v).1.path) :=
  (OracleMap.fst _ _).comp ((splitOracleMessages p₁ p₂ v).comp msgs)

/-- The oracle messages of the suffix view, from those of a view of an appended protocol. -/
def suffixMsgs {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (v : ViewTranscript (p₁.append p₂))
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) :
    OracleMap FullB (oracleMessageBundle (p₂ (Generic.Transcript.split p₁ p₂ v).1.path)
      (Generic.Transcript.split p₁ p₂ v).2.path) :=
  (OracleMap.snd _ _).comp ((splitOracleMessages p₁ p₂ v).comp msgs)

/-- The statement of `traceOn_compile_bindPath` at each mode. -/
def TraceBindProp (FullB Mid : OracleBundle) (StmtMid : Type) :
    {m : Mode} → {c : OracleScope} → {p₁ : m.Tree} → Public m c Mid StmtMid p₁ → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p₁, s₁ =>
      ∀ (Out : OracleBundle) (StmtOut : Type) (p₂ : Path p₁ → OracleProtocolSpec)
        (s₂ : (path : Path p₁) → StmtMid → Public .oracle (.base Mid) Out StmtOut (p₂ path))
        (v : ViewTranscript (p₁.append p₂)) (route : OracleMap FullB c.bundle)
        (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) (D : FullB.Data),
        VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
            ((s₁.bindPath s₂).compile v route msgs) =
          VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
              (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs)) ++
            if (VerifierComp.eval (c := .base FullB) D
                (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
                  (prefixMsgs v msgs))).1.all VerifierCheck.holds then
              VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
                ((s₂ (Generic.Transcript.split p₁ p₂ v).1.path
                    (VerifierComp.eval (c := .base FullB) D
                      (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
                        (prefixMsgs v msgs))).2).compile
                  (Generic.Transcript.split p₁ p₂ v).2
                  (s₁.leafRoute (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs) D)
                  (suffixMsgs v msgs))
            else []

/-- `traceOn_compile_bindPath` at each mode, by recursion on the first script. -/
theorem traceOn_compile_bindPath_aux {Mid : OracleBundle} {StmtMid : Type} :
    {m : Mode} → {c : OracleScope} → {p₁ : m.Tree} → (s₁ : Public m c Mid StmtMid p₁) →
    TraceBindProp FullB Mid StmtMid s₁
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish outputOracles decision => fun Out StmtOut p₂ s₂ v route msgs D ↦ by
      have h_suf : suffixMsgs (p₁ := .pure ()) (p₂ := p₂) v msgs = msgs :=
        OracleMap.snd_comp_emptyLeft_comp msgs
      refine (VerifierComp.traceOn_bind (c := .base FullB) (OracleMap.id FullB) D _ _).trans ?_
      simp only [compile_mapBundle]
      rw [h_suf]
      rfl
  | .oracle, _, _, .send _ k => fun Out StmtOut p₂ s₂ ⟨x, v⟩ route msgs D ↦
      traceOn_compile_bindPath_aux (k x) Out StmtOut (fun path ↦ p₂ ⟨x, path⟩)
        (fun path ↦ s₂ ⟨x, path⟩) v route msgs D
  | .oracle, c, _, .sendOracle X I (rest := rest) k =>
    fun Out StmtOut p₂ s₂ ⟨⟨⟩, v⟩ route msgs D ↦ by
      have ih := traceOn_compile_bindPath_aux
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))) Out StmtOut
        (fun path ↦ p₂ ⟨⟨⟩, path⟩) (fun path ↦ s₂ ⟨⟨⟩, path⟩) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) D
      have h₁ := OracleMap.fst_comp_fst_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      have h₂ := OracleMap.snd_comp_fst_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      have h₃ := OracleMap.snd_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      simp only [prefixMsgs, suffixMsgs] at ih
      simp only [← h₂, ← h₃] at ih
      refine ih.trans ?_
      erw [← h₁]
      rfl
  | .oracle, _, _, .challenge _ k => fun Out StmtOut p₂ s₂ ⟨ch, v⟩ route msgs D ↦
      traceOn_compile_bindPath_aux (k ch) Out StmtOut (fun path ↦ p₂ ⟨⟨⟩, path⟩)
        (fun path ↦ s₂ ⟨⟨⟩, path⟩) v route msgs D
  | .oracle, _, _, .verifierRun prog k => fun Out StmtOut p₂ s₂ v route msgs D ↦ by
      have ih := traceOn_compile_bindPath_aux
        (k (VerifierComp.eval (c := .base FullB) D (prog.mapBundle route)).2) Out StmtOut p₂ s₂ v
        route msgs D
      refine (VerifierComp.traceOn_bind (c := .base FullB) (OracleMap.id FullB) D _ _).trans ?_
      change (_ ++ if (VerifierComp.eval (c := .base FullB) D
          (prog.mapBundle route)).1.all VerifierCheck.holds = true then
        VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
          (((k (VerifierComp.eval (c := .base FullB) D (prog.mapBundle route)).2).bindPath
            s₂).compile v route msgs) else []) = _
      rw [ih]
      have h_tr : VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
          ((verifierRun prog k).compile (Generic.Transcript.split _ p₂ v).1 route
            (prefixMsgs v msgs)) = _ :=
        VerifierComp.traceOn_bind (c := .base FullB) (OracleMap.id FullB) D _ _
      have h_id : ∀ x : FullB.Data, (OracleMap.id FullB).f x = x := fun _ ↦ rfl
      simp only [h_id] at h_tr
      rw [h_tr]
      simp only [compile, leafRoute, VerifierComp.eval_bind, VerifierComp.eval_mapBundle,
        List.all_append]
      cases (prog.eval (route.f D)).1.all VerifierCheck.holds <;> simp

/-- **The queries of the verifier of a composition.** The compiled verifier of `s₁.bindPath s₂`
makes the queries of `s₁` on the prefix view. If every check of `s₁` holds, it then makes the
queries of `s₂` on the suffix view, from the statement that `s₁` outputs, and reaches the input
oracles of `s₂` through `leafRoute`. If a check of `s₁` fails, it makes no further query. -/
theorem traceOn_compile_bindPath {Mid Out : OracleBundle} {StmtMid : Type} {c : OracleScope}
    {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : Public .oracle c Mid StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Public .oracle (.base Mid) Out StmtOut (p₂ path))
    (v : ViewTranscript (p₁.append p₂)) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) (D : FullB.Data) :
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
        ((s₁.bindPath s₂).compile v route msgs) =
      VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
          (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs)) ++
        if (VerifierComp.eval (c := .base FullB) D
            (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
              (prefixMsgs v msgs))).1.all VerifierCheck.holds then
          VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
            ((s₂ (Generic.Transcript.split p₁ p₂ v).1.path
                (VerifierComp.eval (c := .base FullB) D
                  (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
                    (prefixMsgs v msgs))).2).compile
              (Generic.Transcript.split p₁ p₂ v).2
              (s₁.leafRoute (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs) D)
              (suffixMsgs v msgs))
        else [] :=
  traceOn_compile_bindPath_aux s₁ Out StmtOut p₂ s₂ v route msgs D

/-- The statement of `compile_comp` at each mode. -/
def CompileCompProp (FullB FullB' Out : OracleBundle) (StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Public m c Out StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (φ : OracleMap FullB' FullB) (v : ViewTranscript p) (route : OracleMap FullB c.bundle)
        (msgs : OracleMap FullB (oracleMessageBundle p v.path)),
        s.compile v (route.comp φ) (msgs.comp φ) =
          (s.compile v route msgs).mapBundle (c := .base FullB) (c' := .base FullB') φ

/-- `compile_comp` at each mode, by recursion on the script. -/
theorem compile_comp_aux {FullB' : OracleBundle} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → (s : Public m c Out StmtOut p) →
    CompileCompProp FullB FullB' Out StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ decision => fun φ _ route _ ↦
      (VerifierComp.mapBundle_mapBundle (c' := .base FullB) (c'' := .base FullB') route φ
        decision).symm
  | .oracle, _, _, .send _ k => fun φ ⟨x, v⟩ route msgs ↦ compile_comp_aux (k x) φ v route msgs
  | .oracle, c, _, .sendOracle X I (rest := rest) k => fun φ ⟨⟨⟩, v⟩ route msgs ↦ by
      have ih := compile_comp_aux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) φ v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs)
      have e₁ : ((OracleMap.fst (OracleBundle.of X I) _).comp msgs).comp φ =
          (OracleMap.fst (OracleBundle.of X I) _).comp (msgs.comp φ) :=
        OracleMap.comp_assoc _ _ _
      have e₂ : ((OracleMap.snd (OracleBundle.of X I)
            (oracleMessageBundle rest (Generic.Transcript.path v))).comp msgs).comp φ =
          (OracleMap.snd (OracleBundle.of X I) _).comp (msgs.comp φ) :=
        OracleMap.comp_assoc _ _ _
      rw [OracleMap.pair_comp] at ih
      refine Eq.trans ?_ ih
      rw [e₁, e₂]
      rfl
  | .oracle, _, _, .challenge _ k => fun φ ⟨ch, v⟩ route msgs ↦
      compile_comp_aux (k ch) φ v route msgs
  | .oracle, _, _, .verifierRun prog k => fun φ v route msgs ↦ by
      simp only [compile]
      rw [VerifierComp.mapBundle_bind (c := .base FullB) (c' := .base FullB'),
        VerifierComp.mapBundle_mapBundle (c' := .base FullB) (c'' := .base FullB')]
      exact congrArg _ (funext fun a ↦ compile_comp_aux (k a) φ v route msgs)

/-- The compiled verifier of a script along routes that go through a map `φ` is the compiled
verifier moved along `φ`. -/
theorem compile_comp {FullB' : OracleBundle} {c : OracleScope} {p : OracleProtocolSpec}
    (s : Public .oracle c Out StmtOut p) (φ : OracleMap FullB' FullB) (v : ViewTranscript p)
    (route : OracleMap FullB c.bundle) (msgs : OracleMap FullB (oracleMessageBundle p v.path)) :
    s.compile v (route.comp φ) (msgs.comp φ) =
      (s.compile v route msgs).mapBundle (c := .base FullB) (c' := .base FullB') φ :=
  compile_comp_aux s φ v route msgs

/-- The statement of `leafRoute_f` at each mode. -/
def LeafRouteProp (FullB Out : OracleBundle) (StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Public m c Out StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, _, _, s =>
      ∀ (tr : OracleTranscript _) (route : OracleMap FullB _)
        (msgs : OracleMap FullB (oracleMessageBundle _ (toView _ tr).path)) (D : FullB.Data),
        msgs.f D = viewMessages _ tr →
        (s.leafRoute (toView _ tr) route msgs D).f D = (s.eval (route.f D) tr).2.2

/-- `leafRoute_f` at each mode, by recursion on the script. -/
theorem leafRoute_f_aux :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → (s : Public m c Out StmtOut p) →
    LeafRouteProp FullB Out StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ _ => fun ⟨⟩ _ _ _ _ ↦ rfl
  | .oracle, _, _, .send _ k => fun ⟨x, tr⟩ route msgs D h ↦
      leafRoute_f_aux (k x) tr route msgs D h
  | .oracle, c, _, .sendOracle X I k => fun ⟨x, tr⟩ route msgs D h ↦ by
      have h_snd : ((OracleMap.snd (OracleBundle.of X I) _).comp msgs).f D =
          viewMessages _ tr := by
        change (msgs.f D).2 = viewMessages _ tr
        rw [h]
        rfl
      have ih := leafRoute_f_aux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) tr
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) D h_snd
      have h_pair : (route.pair ((OracleMap.fst (OracleBundle.of X I) _).comp msgs)).f D =
          (route.f D, x) := by
        change (route.f D, (msgs.f D).1) = _
        rw [h]
        rfl
      rw [h_pair] at ih
      exact ih
  | .oracle, _, _, .challenge _ k => fun ⟨ch, tr⟩ route msgs D h ↦
      leafRoute_f_aux (k ch) tr route msgs D h
  | .oracle, _, _, .verifierRun prog k => fun tr route msgs D h ↦
      leafRoute_f_aux (k (prog.eval (route.f D)).2) tr route msgs D h

/-- **What the leaf route reaches.** On the view of a full transcript `tr`, with `msgs` answering
the oracle messages of `tr`, the data of the leaf route is the output oracle data of `eval`. -/
theorem leafRoute_f {c : OracleScope} {p : OracleProtocolSpec}
    (s : Public .oracle c Out StmtOut p) (tr : OracleTranscript p)
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (D : FullB.Data)
    (h : msgs.f D = viewMessages p tr) :
    (s.leafRoute (toView p tr) route msgs D).f D = (s.eval (route.f D) tr).2.2 :=
  leafRoute_f_aux s tr route msgs D h

/-! ### The leaf route of a composition -/

/-- The statement of `leafRoute_mapBundle` at each mode. -/
def LeafMapBundleProp (FullB Out : OracleBundle) (StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Public m c Out StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (c' : OracleScope) (m : OracleMap c'.bundle c.bundle) (v : ViewTranscript p)
        (route : OracleMap FullB c'.bundle)
        (msgs : OracleMap FullB (oracleMessageBundle p v.path)) (D : FullB.Data),
        (s.mapBundle m).leafRoute v route msgs D = s.leafRoute v (m.comp route) msgs D

/-- `leafRoute_mapBundle` at each mode, by recursion on the script. -/
theorem leafRoute_mapBundle_aux :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → (s : Public m c Out StmtOut p) →
    LeafMapBundleProp FullB Out StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish outputOracles _ => fun _ m _ route _ _ ↦
      OracleMap.comp_assoc outputOracles m route
  | .oracle, _, _, .send _ k => fun c' m ⟨x, v⟩ route msgs D ↦
      leafRoute_mapBundle_aux (k x) c' m v route msgs D
  | .oracle, c, _, .sendOracle X I k => fun c' m ⟨⟨⟩, v⟩ route msgs D ↦ by
      have ih := leafRoute_mapBundle_aux
        (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (.extend c' (OracleBundle.of X I)) (m.par (OracleMap.id (OracleBundle.of X I))) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) D
      rw [OracleMap.par_id_comp_pair] at ih
      exact ih
  | .oracle, _, _, .challenge _ k => fun c' m ⟨ch, v⟩ route msgs D ↦
      leafRoute_mapBundle_aux (k ch) c' m v route msgs D
  | .oracle, _, _, .verifierRun prog k => fun c' m v route msgs D ↦ by
      simp only [mapBundle, leafRoute, VerifierComp.eval_mapBundle]
      exact leafRoute_mapBundle_aux (k _) c' m v route msgs D

/-- The leaf route of a script moved along an oracle map: the route goes through the map. -/
theorem leafRoute_mapBundle {c c' : OracleScope} {p : OracleProtocolSpec}
    (s : Public .oracle c Out StmtOut p) (m : OracleMap c'.bundle c.bundle)
    (v : ViewTranscript p) (route : OracleMap FullB c'.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) (D : FullB.Data) :
    (s.mapBundle m).leafRoute v route msgs D = s.leafRoute v (m.comp route) msgs D :=
  leafRoute_mapBundle_aux s c' m v route msgs D

/-- The statement of `leafRoute_bindPath` at each mode. -/
def LeafBindProp (FullB Mid : OracleBundle) (StmtMid : Type) :
    {m : Mode} → {c : OracleScope} → {p₁ : m.Tree} → Public m c Mid StmtMid p₁ → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p₁, s₁ =>
      ∀ (Out : OracleBundle) (StmtOut : Type) (p₂ : Path p₁ → OracleProtocolSpec)
        (s₂ : (path : Path p₁) → StmtMid → Public .oracle (.base Mid) Out StmtOut (p₂ path))
        (v : ViewTranscript (p₁.append p₂)) (route : OracleMap FullB c.bundle)
        (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) (D : FullB.Data),
        (s₁.bindPath s₂).leafRoute v route msgs D =
          (s₂ (Generic.Transcript.split p₁ p₂ v).1.path
              (VerifierComp.eval (c := .base FullB) D
                (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
                  (prefixMsgs v msgs))).2).leafRoute
            (Generic.Transcript.split p₁ p₂ v).2
            (s₁.leafRoute (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs) D)
            (suffixMsgs v msgs) D

/-- `leafRoute_bindPath` at each mode, by recursion on the first script. -/
theorem leafRoute_bindPath_aux {Mid : OracleBundle} {StmtMid : Type} :
    {m : Mode} → {c : OracleScope} → {p₁ : m.Tree} → (s₁ : Public m c Mid StmtMid p₁) →
    LeafBindProp FullB Mid StmtMid s₁
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish outputOracles decision => fun Out StmtOut p₂ s₂ v route msgs D ↦ by
      have h_suf : suffixMsgs (p₁ := .pure ()) (p₂ := p₂) v msgs = msgs :=
        OracleMap.snd_comp_emptyLeft_comp msgs
      simp only [bindPath, leafRoute, leafRoute_mapBundle, compile, VerifierComp.eval_mapBundle]
      rw [h_suf]
      rfl
  | .oracle, _, _, .send _ k => fun Out StmtOut p₂ s₂ ⟨x, v⟩ route msgs D ↦
      leafRoute_bindPath_aux (k x) Out StmtOut (fun path ↦ p₂ ⟨x, path⟩)
        (fun path ↦ s₂ ⟨x, path⟩) v route msgs D
  | .oracle, c, _, .sendOracle X I (rest := rest) k =>
    fun Out StmtOut p₂ s₂ ⟨⟨⟩, v⟩ route msgs D ↦ by
      have ih := leafRoute_bindPath_aux
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))) Out StmtOut
        (fun path ↦ p₂ ⟨⟨⟩, path⟩) (fun path ↦ s₂ ⟨⟨⟩, path⟩) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) D
      have h₁ := OracleMap.fst_comp_fst_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      have h₂ := OracleMap.snd_comp_fst_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      have h₃ := OracleMap.snd_comp_split
        (splitOracleMessages rest (fun path ↦ p₂ ⟨⟨⟩, path⟩) v) msgs
      simp only [prefixMsgs, suffixMsgs] at ih
      simp only [← h₂, ← h₃] at ih
      refine ih.trans ?_
      erw [← h₁]
      rfl
  | .oracle, _, _, .challenge _ k => fun Out StmtOut p₂ s₂ ⟨ch, v⟩ route msgs D ↦
      leafRoute_bindPath_aux (k ch) Out StmtOut (fun path ↦ p₂ ⟨⟨⟩, path⟩)
        (fun path ↦ s₂ ⟨⟨⟩, path⟩) v route msgs D
  | .oracle, _, _, .verifierRun prog k => fun Out StmtOut p₂ s₂ v route msgs D ↦ by
      have ih := leafRoute_bindPath_aux (k (prog.eval (route.f D)).2) Out StmtOut p₂ s₂ v
        route msgs D
      simp only [bindPath, leafRoute, compile, VerifierComp.eval_bind,
        VerifierComp.eval_mapBundle] at ih ⊢
      exact ih

/-- **The leaf route of a composition.** The route to the output oracles at the leaf of
`s₁.bindPath s₂` is the leaf route of `s₂` on the suffix view, from the statement that `s₁`
outputs, through the leaf route of `s₁`. -/
theorem leafRoute_bindPath {Mid Out : OracleBundle} {StmtMid : Type} {c : OracleScope}
    {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : Public .oracle c Mid StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Public .oracle (.base Mid) Out StmtOut (p₂ path))
    (v : ViewTranscript (p₁.append p₂)) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle (p₁.append p₂) v.path)) (D : FullB.Data) :
    (s₁.bindPath s₂).leafRoute v route msgs D =
      (s₂ (Generic.Transcript.split p₁ p₂ v).1.path
          (VerifierComp.eval (c := .base FullB) D
            (s₁.compile (Generic.Transcript.split p₁ p₂ v).1 route
              (prefixMsgs v msgs))).2).leafRoute
        (Generic.Transcript.split p₁ p₂ v).2
        (s₁.leafRoute (Generic.Transcript.split p₁ p₂ v).1 route (prefixMsgs v msgs) D)
        (suffixMsgs v msgs) D :=
  leafRoute_bindPath_aux s₁ Out StmtOut p₂ s₂ v route msgs D

section Parts

variable {In Mid : OracleBundle} {StmtMid : Type}
  {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec}

/-- The input oracles of the prefix, through `prefixRoute`. -/
theorem fst_comp_prefixRoute (v : ViewTranscript (p₁.append p₂)) :
    (OracleMap.fst In _).comp (OracleVerifier.prefixRoute (inputOracles := In) v) =
      OracleMap.fst In (oracleMessageBundle (p₁.append p₂) v.path) := by
  have h := OracleMap.fst_comp_fst_comp_split (In := In) (splitOracleMessages p₁ p₂ v)
    (OracleMap.id _)
  rw [OracleMap.comp_id, OracleMap.comp_id] at h
  exact h

/-- The oracle messages of the prefix, through `prefixRoute`. -/
theorem snd_comp_prefixRoute (v : ViewTranscript (p₁.append p₂)) :
    (OracleMap.snd In _).comp (OracleVerifier.prefixRoute (inputOracles := In) v) =
      prefixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path)) := by
  have h := OracleMap.snd_comp_fst_comp_split (In := In) (splitOracleMessages p₁ p₂ v)
    (OracleMap.id _)
  rw [OracleMap.comp_id, OracleMap.comp_id] at h
  exact h

/-- The trace of a compiled verifier moved along a map `φ`, by its trace on the data that `φ`
gives. -/
theorem traceOn_mapBundle_eq_flatMap {FullB FullB' : OracleBundle} {α : Type}
    (φ : OracleMap FullB' FullB) (D : FullB'.Data) (prog : VerifierComp (.base FullB) α) :
    VerifierComp.traceOn (c := .base FullB') (OracleMap.id FullB') D
        (prog.mapBundle (c' := .base FullB') φ) =
      (VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) (φ.f D) prog).flatMap fun e ↦
        (loggedRun (FullB'.answer D) (φ.impl e.1)).2 := by
  rw [VerifierComp.traceOn_mapBundle (c := .base FullB) (c' := .base FullB'), OracleMap.comp_id]
  exact VerifierComp.traceOn_eq_flatMap φ D prog

/-- **The queries of the verifier of a composition, by those of its parts.** On a view `v` of the
appended protocol and oracle data `D`, the verifier of `s₁.bindPath s₂` makes the queries of the
verifier of `s₁` on the prefix view, each sent through `prefixRoute`. If every check of `s₁`
holds, it then makes the queries of the verifier of `s₂` on the suffix view, each sent through
the route that pairs `leafRoute` with the suffix messages. -/
theorem traceOn_compile_bindPath_parts
    (s₁ : Public .oracle (.base In) Mid StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Public .oracle (.base Mid) Out StmtOut (p₂ path))
    (v : ViewTranscript (p₁.append p₂))
    (D : (pathBundle In (p₁.append p₂) v.path).Data) :
    let FullB := pathBundle In (p₁.append p₂) v.path
    let v₁ := (Generic.Transcript.split p₁ p₂ v).1
    let v₂ := (Generic.Transcript.split p₁ p₂ v).2
    let φ₁ := OracleVerifier.prefixRoute (inputOracles := In) v
    let prog₁ := s₁.compile v₁ (OracleMap.fst In _) (OracleMap.snd In _)
    let φ₂ := (s₁.leafRoute v₁ (OracleMap.fst In _)
      (prefixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path))) D).pair
      (suffixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path)))
    VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D
        ((s₁.bindPath s₂).compile v (OracleMap.fst In _) (OracleMap.snd In _)) =
      ((VerifierComp.traceOn (c := .base _) (OracleMap.id _) (φ₁.f D) prog₁).flatMap fun e ↦
          (loggedRun (FullB.answer D) (φ₁.impl e.1)).2) ++
        if (VerifierComp.eval (c := .base _) (φ₁.f D) prog₁).1.all VerifierCheck.holds then
          (VerifierComp.traceOn (c := .base _) (OracleMap.id _) (φ₂.f D)
            ((s₂ v₁.path (VerifierComp.eval (c := .base _) (φ₁.f D) prog₁).2).compile v₂
              (OracleMap.fst Mid _) (OracleMap.snd Mid _))).flatMap fun e ↦
            (loggedRun (FullB.answer D) (φ₂.impl e.1)).2
        else [] := by
  intro FullB v₁ v₂ φ₁ prog₁ φ₂
  have h₁ : s₁.compile v₁ (OracleMap.fst In _)
      (prefixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path))) =
      prog₁.mapBundle (c := .base _) (c' := .base FullB) φ₁ := by
    rw [← compile_comp, fst_comp_prefixRoute, snd_comp_prefixRoute]
  have h₂ : ∀ mid, (s₂ v₁.path mid).compile v₂
      (s₁.leafRoute v₁ (OracleMap.fst In _)
        (prefixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path))) D)
      (suffixMsgs v (OracleMap.snd In (oracleMessageBundle (p₁.append p₂) v.path))) =
      ((s₂ v₁.path mid).compile v₂ (OracleMap.fst Mid _) (OracleMap.snd Mid _)).mapBundle
        (c := .base _) (c' := .base FullB) φ₂ := by
    intro mid
    rw [← compile_comp, OracleMap.fst_comp_pair, OracleMap.snd_comp_pair]
  rw [traceOn_compile_bindPath, h₁, traceOn_mapBundle_eq_flatMap, VerifierComp.eval_mapBundle]
  refine congrArg (_ ++ ·) ?_
  split_ifs
  · exact (congrArg (VerifierComp.traceOn (c := .base FullB) (OracleMap.id FullB) D)
      (h₂ _)).trans (traceOn_mapBundle_eq_flatMap φ₂ D _)
  · rfl

end Parts

end Public
end Choreo
end Interactive
