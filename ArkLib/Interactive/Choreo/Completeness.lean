/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Composition
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Choreo.Repeat
public import ArkLib.Interactive.Security.Composition.Experiment

/-!
# Perfect completeness of composed scripts

This module proves that `Choreo.bindPath`, `Choreo.bind`, `Choreo.repeatUp` and
`Choreo.repeatDown` preserve perfect completeness. Perfect completeness is stated on the joint
run (`Choreo.jointRun`). The joint run is the meaning of a script in which the honest prover and
the verifier run together.
`Choreo.PerfectlyComplete s relIn relOut` says that every possible outcome of the joint run on an
input in `relIn` accepts, and that the prover's output lies in `relOut`. The theorem
`Choreo.oracleReduction_completeness_of_jointRun` turns it into completeness with error `0` of the
projected oracle reduction, for every challenge oracle (`Choreo.PerfectlyComplete.completeness`).

The composition theorems rest on one decomposition of the joint run of `s₁.bindPath s₂`. The run
is the run of `s₁` followed by the run of `s₂`, as an equality of programs
(`Choreo.jointRunAux_bindPath`). The completeness theorems use its consequence for the possible
outcomes (`Choreo.support_jointRunAux_bindPath`). Every possible outcome of the composed run is the
outcome of a run of `s₂` started from a possible outcome of `s₁`. That run of `s₂` starts with the
intermediate statement, the intermediate oracle data and the prover's state that `s₁` outputs. Its
running verdict is the verdict of `s₁`.

## Main definitions

* `Choreo.liftFst`, `Choreo.liftSnd`: a program of one part of a composition, run in the oracles of
  the composed protocol.
* `Choreo.withDraw`: a program over coins and challenges, run with a given challenge sampler.
* `Choreo.PerfectlyComplete`: every possible outcome of the joint run accepts and lands in the
  output relation.

## Main statements

* `Choreo.jointRunAux_mapBundle`: the joint run of `s.mapBundle m` on `d'` is the joint run of `s`
  on `m.f d'`.
* `Choreo.jointRunAux_bindPath`: the joint run of `s₁.bindPath s₂` is that of `s₁` followed by that
  of `s₂`. `Choreo.withDraw_jointRunAux_bindPath` states it under a challenge sampler.
* `Choreo.support_jointRunAux_bindPath`: the decomposition of the possible outcomes of
  `s₁.bindPath s₂`.
* `Choreo.PerfectlyComplete.bindPath`, `Choreo.PerfectlyComplete.bind`: perfect completeness of a
  composition from that of its parts, through an intermediate relation.
* `Choreo.PerfectlyComplete.repeatUp`: perfect completeness of a loop from that of each round,
  through a relation `rels i` at each boundary.
* `Choreo.PerfectlyComplete.repeatDown`: the same for a loop that counts down.
* `Choreo.PerfectlyComplete.completeness`: the corollary for the projected oracle reduction.

## Implementation notes

`Choreo.jointRunAux_bindPath` is proved by induction on `s₁`. The joint run lifts each sub-run into
the challenge oracle of a larger protocol, and the step at a move says that this lift commutes with
`liftFst` and `liftSnd`. A check is a `verifierRun` step (`Choreo.check`) and needs no case of its
own. Each lift answers every query and therefore keeps the support, so the statement about possible
outcomes follows.

`ArkLib.Interactive.Choreo.CompletenessError` states completeness with an error. There a script
is complete outside named bad events at its challenges (`Choreo.CompleteOutside`), and the bound
on those events gives the error. Composition appends the bad events of the parts.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ### Supports of the lifts of the joint run -/

section lifts

/-- The lift of a sub-run below a move keeps its support. The lift answers each coin query by a
coin query and each challenge query by a challenge query, which may return any value. -/
theorem support_simulateQ_liftChalChild {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    support (simulateQ (liftChalChild roles b) oa) = support oa :=
  support_simulateQ_of_support_eq_univ _
    (fun t => by rcases t with q | ch <;> exact OracleComp.support_query _) oa

/-- Running prover coins in the oracles of the joint run keeps their support. -/
theorem support_liftUnif {m : Mode} {p : m.Tree} {α : Type} (comp : ProbComp α) :
    support (liftUnif (m := m) (p := p) comp) = support comp :=
  support_simulateQ_of_support_eq_univ _ (fun t => by simp [liftUnifImpl]) comp

/-- The root challenge of the joint run may be any value. -/
theorem support_drawRootChal (m : Mode) {C : Type} {rest : m.Tree} :
    support (drawRootChal m (C := C) (rest := rest)) = Set.univ := by
  cases m <;> exact OracleComp.support_query _

/-- The lift of the sub-run after a public message keeps its support. -/
theorem support_simulateQ_liftChalMessage (m : Mode) {X : Type} {rest : X → m.Tree} (x : X)
    {α : Type} (oa : OracleComp (unifSpec + challengeSpec m.roles (rest x)) α) :
    support (simulateQ (liftChalMessage m x) oa) = support oa := by
  cases m
  · exact support_simulateQ_liftChalChild plainRoles (a := .message X) (next := rest) x oa
  · exact support_simulateQ_liftChalChild oracleRoles (a := .message X) (next := rest) x oa

/-- The lift of the sub-run after a challenge keeps its support. -/
theorem support_simulateQ_liftChalChallenge (m : Mode) {C : Type} {rest : m.Tree} {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec m.roles rest) α) :
    support (simulateQ (liftChalChallenge m (C := C)) oa) = support oa := by
  cases m
  · exact support_simulateQ_liftChalChild plainRoles (a := .challenge C) (next := fun _ => rest)
      () oa
  · exact support_simulateQ_liftChalChild oracleRoles (a := .challenge C) (next := fun _ => rest)
      () oa

/-- The lift of the sub-run after an oracle message keeps its support. -/
theorem support_simulateQ_liftChalOracle {X : Type} {I : OracleInterface X}
    {rest : OracleProtocolSpec} {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    support (simulateQ (liftChalOracle (X := X) (I := I)) oa) = support oa :=
  support_simulateQ_liftChalChild oracleRoles (a := .oracle X I) (next := fun _ => rest) () oa

end lifts

/-! ### Joint run of a transported script -/

/-- **Joint run along an oracle map.** The joint run of `s.mapBundle m` on the oracle data `d'` is
the joint run of `s` on `m.f d'`. -/
theorem jointRunAux_mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    (s : Choreo mode c Out P Q StmtOut p) → (m : OracleMap c'.bundle c.bundle) →
    (pState : P) → (d' : c'.bundle.Data) → (ok : Bool) →
    (s.mapBundle m).jointRunAux pState d' ok = s.jointRunAux pState (m.f d') ok
  | _, _, _, _, _, _, _, _, .finish _ _, _, _, _, _ => by
      simp only [mapBundle, jointRunAux, VerifierComp.eval_mapBundle, OracleMap.comp,
        Function.comp_apply]
  | .plain, _, _, _, _, _, _, _, .send _ _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .send _ _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, c, c', _, _, _, _, _, .sendOracle X I _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      refine bind_congr fun _ => ?_
      rw [jointRunAux_mapBundle]
      rfl
  | .plain, _, _, _, _, _, _, _, .challenge _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | .oracle, _, _, _, _, _, _, _, .challenge _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => by rw [jointRunAux_mapBundle]
  | _, _, _, _, _, _, _, _, .proverUpdate _ k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux]
      exact bind_congr fun _ => jointRunAux_mapBundle k m _ d' ok
  | _, _, _, _, _, _, _, _, .verifierRun prog k, m, pState, d', ok => by
      simp only [mapBundle, jointRunAux, VerifierComp.eval_mapBundle]
      exact jointRunAux_mapBundle _ m pState d' _

/-! ### The joint run of a composition -/

/-- The verdict `if b then some x else none` is present exactly when `b` holds. -/
private theorem isSome_ite_some_none {α : Type} (b : Bool) (x : α) :
    (if b = true then some x else none).isSome = b := by
  cases b <;> rfl

section stageLifts
variable {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The challenge query at `c`, in the oracles of the joint run on `p`. -/
def chalQ (p : FreeM P Unit) (c : ChallengeNode roles p) :
    OracleComp (unifSpec + challengeSpec roles p) (challengeSpec roles p c) :=
  liftM ((unifSpec + challengeSpec roles p).query (.inr c))

/-- Run a program of the first part of a composition in the oracles of the composed protocol. Coin
queries stay as they are. A challenge query of `p₁` becomes the query at the same node of
`FreeM.append p₁ p₂`. -/
def liftFst (p₁ : FreeM P Unit) (p₂ : Path p₁ → FreeM P Unit) :
    QueryImpl (unifSpec + challengeSpec roles p₁)
      (OracleComp (unifSpec + challengeSpec roles (FreeM.append p₁ p₂))) :=
  coinStageQueries ⟨prefixDraw roles p₁ p₂ (chalQ roles _)⟩

/-- Run a program of the second part of a composition, on the path `path` of the first part, in the
oracles of the composed protocol. -/
def liftSnd (p₁ : FreeM P Unit) (p₂ : Path p₁ → FreeM P Unit) (path : Path p₁) :
    QueryImpl (unifSpec + challengeSpec roles (p₂ path))
      (OracleComp (unifSpec + challengeSpec roles (FreeM.append p₁ p₂))) :=
  coinStageQueries ⟨suffixDraw roles p₁ p₂ (chalQ roles _) path⟩

variable {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a) {α : Type}

/-- The lift below the move `b` in the composed protocol. -/
private abbrev childQ (p₂ : Path (.liftBind a next) → FreeM P Unit) :=
  liftChalChild roles (a := a) (next := fun b => (next b).append fun path => p₂ ⟨b, path⟩) b

/-- Lifting to the composed protocol commutes with lifting below a move, for the first part. -/
private theorem simulateQ_liftFst_child (p₂ : Path (.liftBind a next) → FreeM P Unit)
    (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    simulateQ (liftFst roles (.liftBind a next) p₂) (simulateQ (liftChalChild roles b) oa) =
      simulateQ (childQ roles b p₂)
        (simulateQ (liftFst roles (next b) fun path => p₂ ⟨b, path⟩) oa) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa).trans
    (QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := ⟨fun t => simulateQ (childQ roles b p₂)
      (liftFst roles (next b) (fun path => p₂ ⟨b, path⟩) t)⟩) (fun t => rfl) oa).symm
  rcases t with q | c
  · exact (simulateQ_spec_query _ _).trans (simulateQ_spec_query (childQ roles b p₂) (.inl q)).symm
  · refine (simulateQ_spec_query _ _).trans ?_
    change prefixDraw roles (next b) (fun path => p₂ ⟨b, path⟩) _ c =
      simulateQ (childQ roles b p₂) (prefixDraw roles (next b) (fun path => p₂ ⟨b, path⟩)
        (chalQ roles _) c)
    refine Eq.trans ?_ (prefixDraw_comp roles (m := OracleComp (unifSpec + challengeSpec roles
      ((next b).append fun path => p₂ ⟨b, path⟩)))
      (m' := OracleComp (unifSpec + challengeSpec roles (.liftBind a fun b =>
        (next b).append fun path => p₂ ⟨b, path⟩)))
      (fun x => simulateQ (childQ roles b p₂) x) (next b)
      (fun path => p₂ ⟨b, path⟩) (chalQ roles _) c)
    exact congrArg (fun dr => prefixDraw roles (next b) (fun path => p₂ ⟨b, path⟩) dr c)
      (funext fun c' => (simulateQ_spec_query (childQ roles b p₂) (.inr c')).symm)

/-- Lifting to the composed protocol commutes with lifting below a move, for the second part. -/
private theorem simulateQ_liftSnd_child (p₂ : Path (.liftBind a next) → FreeM P Unit)
    (path : Path (next b))
    (oa : OracleComp (unifSpec + challengeSpec roles (p₂ ⟨b, path⟩)) α) :
    simulateQ (liftSnd roles (.liftBind a next) p₂ ⟨b, path⟩) oa =
      simulateQ (childQ roles b p₂)
        (simulateQ (liftSnd roles (next b) (fun path => p₂ ⟨b, path⟩) path) oa) := by
  refine (QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) oa).symm
  rcases t with q | c
  · exact simulateQ_spec_query (childQ roles b p₂) (.inl q)
  · change simulateQ (childQ roles b p₂) (suffixDraw roles (next b) (fun path => p₂ ⟨b, path⟩)
        (chalQ roles _) path c) = suffixDraw roles (next b) (fun path => p₂ ⟨b, path⟩) _ path c
    refine (suffixDraw_comp roles (m := OracleComp (unifSpec + challengeSpec roles
      ((next b).append fun path => p₂ ⟨b, path⟩)))
      (m' := OracleComp (unifSpec + challengeSpec roles (.liftBind a fun b =>
        (next b).append fun path => p₂ ⟨b, path⟩)))
      (fun x => simulateQ (childQ roles b p₂) x) (next b)
      (fun path => p₂ ⟨b, path⟩) (chalQ roles _) path c).symm.trans ?_
    exact congrArg (fun dr => suffixDraw roles (next b) (fun path => p₂ ⟨b, path⟩) dr path c)
      (funext fun c' => (simulateQ_spec_query (childQ roles b p₂) (.inr c')))
end stageLifts

/-- The lift of the first part keeps prover coins. -/
private theorem simulateQ_liftFst_liftUnif {m : Mode} (p₁ : m.Tree) (p₂ : Path p₁ → m.Tree)
    {α : Type} (oa : ProbComp α) :
    simulateQ (liftFst m.roles p₁ p₂) (liftUnif oa) = liftUnif oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => simulateQ_spec_query (liftFst m.roles p₁ p₂)
    (Sum.inl q)) oa

/-- The lift of the first part keeps the root challenge. -/
private theorem simulateQ_liftFst_drawRootChal (m : Mode) {C : Type} {rest : m.Tree}
    (p₂ : Path (m.challenge C rest) → m.Tree) :
    simulateQ (liftFst m.roles (m.challenge C rest) p₂) (drawRootChal m) =
      match m, rest, p₂ with
      | .plain, rest, p₂ =>
          drawRootChal .plain (C := C) (rest := rest.append fun path => p₂ ⟨⟨⟩, path⟩)
      | .oracle, rest, p₂ =>
          drawRootChal .oracle (C := C) (rest := rest.append fun path => p₂ ⟨⟨⟩, path⟩) := by
  cases m
  · exact simulateQ_spec_query (liftFst plainRoles (.liftBind (.challenge C) fun _ => rest) p₂)
      (.inr ⟨.inl ⟨⟩, rfl⟩)
  · exact simulateQ_spec_query (liftFst oracleRoles (.liftBind (.challenge C) fun _ => rest) p₂)
      (.inr ⟨.inl ⟨⟩, rfl⟩)

/-- One move in front of a composition. This is the step of `jointRunAux_bindPath` at every move. -/
private theorem step_bindPath {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0) {a : P.A}
    {next : P.B a → FreeM P Unit} (p₂ : Path (.liftBind a next) → FreeM P Unit)
    (x : Move roles a) {A B V W : Type}
    (r₁ : OracleComp (unifSpec + challengeSpec roles (next (roles.toFunB a x)))
      ((_ : Generic.Transcript roles (next (roles.toFunB a x))) × A × V))
    (r₂ : (o : (_ : Generic.Transcript roles (next (roles.toFunB a x))) × A × V) →
      OracleComp (unifSpec + challengeSpec roles (p₂ ⟨roles.toFunB a x, o.1.path⟩))
        ((_ : Generic.Transcript roles (p₂ ⟨roles.toFunB a x, o.1.path⟩)) × B × W)) :
    (simulateQ (childQ roles (roles.toFunB a x) p₂) (do
        let o₁ ← simulateQ (liftFst roles (next (roles.toFunB a x))
          fun path => p₂ ⟨roles.toFunB a x, path⟩) r₁
        let o₂ ← simulateQ (liftSnd roles (next (roles.toFunB a x))
          (fun path => p₂ ⟨roles.toFunB a x, path⟩) o₁.1.path) (r₂ o₁)
        pure (⟨Generic.Transcript.append _ _ o₁.1 o₂.1, o₂.2⟩ :
          (_ : Generic.Transcript roles ((next (roles.toFunB a x)).append
            fun path => p₂ ⟨roles.toFunB a x, path⟩)) × B × W)) >>= fun res =>
      pure (⟨⟨x, res.1⟩, res.2⟩ : (_ : Generic.Transcript roles
        (FreeM.append (.liftBind a next) p₂)) × B × W)) =
    simulateQ (liftFst roles (.liftBind a next) p₂) (simulateQ (liftChalChild roles _) r₁) >>=
      fun o₁ => simulateQ (liftSnd roles (.liftBind a next) p₂ ⟨roles.toFunB a x, o₁.1.path⟩)
        (r₂ o₁) >>= fun o₂ =>
      pure (⟨Generic.Transcript.append (.liftBind a next) p₂ ⟨x, o₁.1⟩ o₂.1, o₂.2⟩ :
        (_ : Generic.Transcript roles (FreeM.append (.liftBind a next) p₂)) × B × W) := by
  rw [simulateQ_liftFst_child]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc]
  refine bind_congr fun o₁ => ?_
  rw [simulateQ_liftSnd_child]
  refine bind_congr fun o₂ => ?_
  rw [LawfulMonad.pure_bind]
  rfl

/-- After the empty protocol, the second part is the whole protocol. -/
private theorem simulateQ_liftSnd_pure {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (p₂ : Path (.pure ⟨⟩ : FreeM P Unit) → FreeM P Unit) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles (p₂ ⟨⟩)) α) :
    simulateQ (liftSnd roles (.pure ⟨⟩) p₂ ⟨⟩) oa = oa := by
  have h : liftSnd roles (.pure ⟨⟩) p₂ ⟨⟩ = QueryImpl.id' _ := by
    ext (q | c) <;> rfl
  rw [h, simulateQ_id']

/-- **The joint run of a composition.** The joint run of `s₁.bindPath s₂` is the joint run of `s₁`
followed by that of `s₂`. The run of `s₂` is on the path of `s₁`'s transcript. It starts from the
output statement, the output oracle data and the prover's final state of `s₁`, and its running
verdict is whether `s₁` accepted. `liftFst` and `liftSnd` send the challenge queries of the parts
to the composed protocol. This is an equality of programs, so it holds for every challenge oracle,
also a stateful one. -/
theorem jointRunAux_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    (s₁.bindPath s₂).jointRunAux pState d ok = (do
      let o₁ ← simulateQ (liftFst m.roles p₁ p₂) (s₁.jointRunAux pState d ok)
      let o₂ ← simulateQ (liftSnd m.roles p₁ p₂ o₁.1.path)
        ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2 o₁.2.2.isSome)
      pure ⟨Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2⟩)
  | _, _, _, _, _, _, _, _, _, _, _, .finish oo dec, s₂, q, d, ok => by
      simp only [bindPath, jointRunAux, jointRunAux_mapBundle, simulateQ_pure,
        LawfulMonad.pure_bind, isSome_ite_some_none]
      refine Eq.trans ?_ (congrArg (· >>= _) (simulateQ_liftSnd_pure _ _ _).symm)
      exact (bind_pure _).symm
  | .plain, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_liftUnif]
      refine bind_congr fun ⟨x, p'⟩ => ?_
      rw [jointRunAux_bindPath (k x)]
      simp only [simulateQ_pure, LawfulMonad.pure_bind]
      exact step_bindPath plainRoles (a := .message X) _ x _ _
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_liftUnif]
      refine bind_congr fun ⟨x, p'⟩ => ?_
      rw [jointRunAux_bindPath (k x)]
      simp only [simulateQ_pure, LawfulMonad.pure_bind]
      exact step_bindPath oracleRoles (a := .message X) _ x _ _
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracle X I msg k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_liftUnif]
      refine bind_congr fun ⟨x, p'⟩ => ?_
      rw [jointRunAux_bindPath (k _)]
      simp only [simulateQ_pure, LawfulMonad.pure_bind]
      exact step_bindPath oracleRoles (a := .oracle X I) _ x _ _
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_drawRootChal]
      refine bind_congr fun ch => ?_
      rw [jointRunAux_bindPath (k ch)]
      simp only [simulateQ_pure, LawfulMonad.pure_bind]
      exact step_bindPath plainRoles (a := .challenge C) _ ch _ _
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_drawRootChal]
      refine bind_congr fun ch => ?_
      rw [jointRunAux_bindPath (k ch)]
      simp only [simulateQ_pure, LawfulMonad.pure_bind]
      exact step_bindPath oracleRoles (a := .challenge C) _ ch _ _
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate step k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux, simulateQ_bind, bind_assoc]
      rw [simulateQ_liftFst_liftUnif]
      exact bind_congr fun p' => jointRunAux_bindPath k s₂ p' d ok
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun prog k, s₂, pState, d, ok => by
      simp only [bindPath, jointRunAux]
      exact jointRunAux_bindPath _ s₂ pState d _

section draws
variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- A challenge sampler of `p`: a distribution of the challenge at each challenge node. -/
abbrev Sampler (roles : PFunctor.Lens P rolePoly0) (p : FreeM P Unit) :=
  (c : ChallengeNode roles p) → ProbComp (challengeSpec roles p c)

/-- Run a program over coins and challenges, and draw each challenge with `draw`. -/
def withDraw {p : FreeM P Unit} (draw : Sampler roles p) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles p) α) : ProbComp α :=
  simulateQ (QueryImpl.id' unifSpec + (⟨draw⟩ : QueryImpl (challengeSpec roles p) ProbComp)) oa

/-- `withDraw draw` is the experiment of the stateless challenge oracle that samples with `draw`. -/
theorem experiment_ofStateless_eq_withDraw {p : FreeM P Unit} (draw : Sampler roles p) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec roles p) α) :
    (StatefulOracle.ofStateless (⟨draw⟩ : QueryImpl (challengeSpec roles p) ProbComp)).experiment
      oa = withDraw draw oa :=
  experiment_ofStateless _ _

variable {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit} (draw₁ : Sampler roles p₁)
  (draw₂ : (path : Path p₁) → Sampler roles (p₂ path)) {α : Type}

/-- Under a combined sampler, a program of the first part runs with the first sampler. -/
theorem withDraw_liftFst (oa : OracleComp (unifSpec + challengeSpec roles p₁) α) :
    withDraw (combineDraw roles p₁ p₂ draw₁ draw₂) (simulateQ (liftFst roles p₁ p₂) oa) =
      withDraw draw₁ oa :=
  (simulateQ_coinStageQueries_prefixDraw ⟨combineDraw roles p₁ p₂ draw₁ draw₂⟩ oa).trans
    (congrArg (fun dr : Sampler roles p₁ => withDraw dr oa)
      (prefixDraw_combineDraw roles p₁ p₂ draw₁ draw₂))

/-- Under a combined sampler, a program of the second part runs with the second sampler. -/
theorem withDraw_liftSnd (path : Path p₁)
    (oa : OracleComp (unifSpec + challengeSpec roles (p₂ path)) α) :
    withDraw (combineDraw roles p₁ p₂ draw₁ draw₂) (simulateQ (liftSnd roles p₁ p₂ path) oa) =
      withDraw (draw₂ path) oa :=
  (simulateQ_coinStageQueries_suffixDraw ⟨combineDraw roles p₁ p₂ draw₁ draw₂⟩ path oa).trans
    (congrArg (fun dr : (path : Path p₁) → Sampler roles (p₂ path) => withDraw (dr path) oa)
      (suffixDraw_combineDraw roles p₁ p₂ draw₁ draw₂))
end draws

/-- **The joint run of a composition under a challenge sampler.** Under the sampler that combines
`draw₁` and `draw₂`, the joint run of `s₁.bindPath s₂` is the joint run of `s₁` under `draw₁`,
followed by the joint run of `s₂` under `draw₂`. -/
theorem withDraw_jointRunAux_bindPath {m : Mode} {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type} {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (draw₁ : Sampler m.roles p₁) (draw₂ : (path : Path p₁) → Sampler m.roles (p₂ path))
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path))
    (pState : P) (d : c.bundle.Data) (ok : Bool) :
    withDraw (combineDraw m.roles p₁ p₂ draw₁ draw₂) ((s₁.bindPath s₂).jointRunAux pState d ok) =
      (do
        let o₁ ← withDraw draw₁ (s₁.jointRunAux pState d ok)
        let o₂ ← withDraw (draw₂ o₁.1.path)
          ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2 o₁.2.2.isSome)
        pure ⟨Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2⟩) := by
  rw [jointRunAux_bindPath, ← withDraw_liftFst draw₁ draw₂]
  refine (simulateQ_bind _ _ _).trans (bind_congr fun o₁ => ?_)
  rw [← withDraw_liftSnd draw₁ draw₂]
  exact (simulateQ_bind _ _ _).trans (bind_congr fun o₂ => simulateQ_pure _ _)

/-! ### The possible outcomes of a composition -/

/-- The lift of the first part of a composition keeps the support. -/
theorem support_simulateQ_liftFst {m : Mode} (p₁ : m.Tree) (p₂ : Path p₁ → m.Tree) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec m.roles p₁) α) :
    support (simulateQ (liftFst m.roles p₁ p₂) oa) = support oa := by
  refine support_simulateQ_of_support_eq_univ _ (fun t => ?_) oa
  rcases t with q | ch
  · exact OracleComp.support_query _
  · refine (prefixDraw_comp m.roles (m := OracleComp (unifSpec + challengeSpec m.roles
      (FreeM.append p₁ p₂))) (m' := Set) (fun x => support x) p₁ p₂
      (chalQ m.roles _) ch).symm.trans ?_
    refine Eq.trans ?_ (prefixDraw_comp m.roles (m := fun _ => Unit) (m' := Set)
      (fun _ => Set.univ) p₁ p₂ (fun _ => ()) ch)
    exact congrArg (fun dr => prefixDraw m.roles p₁ p₂ dr ch)
      (funext fun c' => OracleComp.support_query _)

/-- The lift of the second part of a composition keeps the support. -/
theorem support_simulateQ_liftSnd {m : Mode} (p₁ : m.Tree) (p₂ : Path p₁ → m.Tree)
    (path : Path p₁) {α : Type}
    (oa : OracleComp (unifSpec + challengeSpec m.roles (p₂ path)) α) :
    support (simulateQ (liftSnd m.roles p₁ p₂ path) oa) = support oa := by
  refine support_simulateQ_of_support_eq_univ _ (fun t => ?_) oa
  rcases t with q | ch
  · exact OracleComp.support_query _
  · refine (suffixDraw_comp m.roles (m := OracleComp (unifSpec + challengeSpec m.roles
      (FreeM.append p₁ p₂))) (m' := Set) (fun x => support x) p₁ p₂
      (chalQ m.roles _) path ch).symm.trans ?_
    refine Eq.trans ?_ (suffixDraw_comp m.roles (m := fun _ => Unit) (m' := Set)
      (fun _ => Set.univ) p₁ p₂ (fun _ => ()) path ch)
    exact congrArg (fun dr => suffixDraw m.roles p₁ p₂ dr path ch)
      (funext fun c' => OracleComp.support_query _)
/-- **The possible outcomes of a composition.** Every possible outcome `obs` of the joint run of
`s₁.bindPath s₂` agrees with a possible outcome `o₂` of the joint run of `s₂` in the prover's
output and the verdict. That run of `s₂` starts from a possible outcome `o₁` of `s₁`. It runs on
the path of `o₁`'s transcript and its output statement, with its output oracle data and the
prover's final state. Its running verdict is whether `o₁` accepted. -/
theorem support_jointRunAux_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    ∀ obs ∈ support ((s₁.bindPath s₂).jointRunAux pState d ok),
      ∃ o₁ ∈ support (s₁.jointRunAux pState d ok),
        ∃ o₂ ∈ support ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2
            o₁.2.2.isSome),
          obs.2 = o₂.2 := by
  intro m c Mid Out P Q R StmtMid StmtOut p₁ p₂ s₁ s₂ pState d ok obs hobs
  simp only [jointRunAux_bindPath, mem_support_bind_iff, support_simulateQ_liftFst,
    support_simulateQ_liftSnd, mem_support_pure_iff] at hobs
  obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := hobs
  exact ⟨o₁, h₁, o₂, h₂, rfl⟩

/-! ### Perfect completeness -/

/-- **Perfect completeness on the joint run.** For every input `(stmt, w) ∈ relIn`, consider the
joint run of `s` from the statement `stmt.1`, the oracle data `stmt.2` and the prover's state `w`.
Every possible outcome of that run accepts the prover's output claim, and that claim with the
prover's final state lies in `relOut`. It holds in both modes. In oracle mode it gives completeness
with error `0` of the projected oracle reduction (`PerfectlyComplete.completeness`). -/
def PerfectlyComplete {m : Mode} {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : m.Tree} (s : StmtIn → Choreo m (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q)) : Prop :=
  ∀ stmt w, (stmt, w) ∈ relIn → ∀ obs ∈ support (jointRun s stmt.1 stmt.2 w),
    obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut

namespace PerfectlyComplete

variable {m : Mode} {In Mid Out : OracleBundle} {StmtIn P Q R StmtMid StmtOut : Type}

/-- **Perfect completeness gives completeness of the oracle reduction.** A perfectly complete
oracle script projects to an oracle reduction that is complete with error `0` for every challenge
oracle. -/
theorem completeness {p : OracleProtocolSpec}
    {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p)) :
    (oracleReduction s).completeness oracle relIn relOut 0 :=
  oracleReduction_completeness_of_jointRun s relIn relOut h oracle

/-- **Perfect completeness of `bindPath`.** Suppose `s₁` is perfectly complete from `relIn` to
`relMid`. Suppose also that `s₂ path` is perfectly complete from `relMid` to `relOut` on every
path of `s₁`'s protocol. Then the composition is perfectly complete from `relIn` to `relOut`. -/
theorem bindPath {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₁ : PerfectlyComplete s₁ relIn relMid)
    (h₂ : ∀ path, PerfectlyComplete (s₂ path) relMid relOut) :
    PerfectlyComplete (fun stmt => (s₁ stmt).bindPath s₂) relIn relOut := by
  intro stmt w hrel obs hobs
  obtain ⟨o₁, ho₁, o₂, ho₂, he⟩ :=
    support_jointRunAux_bindPath (s₁ stmt.1) s₂ w stmt.2 true obs hobs
  obtain ⟨hv₁, hmid⟩ := h₁ stmt w hrel o₁ ho₁
  rw [hv₁, Option.isSome_some] at ho₂
  rw [he]
  exact h₂ o₁.1.path o₁.2.1.1 o₁.2.1.2 hmid o₂ ho₂

/-- **Perfect completeness of `bind`.** If `s₁` is perfectly complete from `relIn` to `relMid` and
`s₂` from `relMid` to `relOut`, then `s₁` followed by `s₂` is perfectly complete from `relIn` to
`relOut`. -/
theorem bind {p₁ p₂ : m.Tree}
    {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₁ : PerfectlyComplete s₁ relIn relMid) (h₂ : PerfectlyComplete s₂ relMid relOut) :
    PerfectlyComplete (fun stmt => (s₁ stmt).bind s₂) relIn relOut :=
  bindPath (p₂ := fun _ => p₂) h₁ fun _ => h₂

/-- **Perfect completeness of `repeatUp`.** Let round `i` be perfectly complete from the relation
`rels i` to `rels (i + 1)`, for every `i < n`, and the tail from `rels n` to `relOut`. Then the
loop is perfectly complete from `rels 0` to `relOut`. -/
theorem repeatUp {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
    {Out : OracleBundle} {R StmtOut : Type} (n : ℕ) {q : m.Tree}
    {body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)}
    {tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q}
    (rels : (i : ℕ) → Set ((T i × (B i).Data) × W i)) {relOut : Set ((StmtOut × Out.Data) × R)}
    (hbody : ∀ i : Fin n, PerfectlyComplete (body i) (rels i) (rels (i + 1)))
    (htail : PerfectlyComplete tail (rels n) relOut) :
    PerfectlyComplete (Choreo.repeatUp n body tail) (rels 0) relOut := by
  induction n generalizing q with
  | zero => exact htail
  | succ n ih =>
    exact ih (fun i => hbody i.castSucc) (bind (hbody (Fin.last n)) htail)

/-- **Perfect completeness of `repeatDown`.** Let round `k` be perfectly complete from the relation
`rels (k + 1)` to `rels k`, for every `k < n`, and the tail from `rels 0` to `relOut`. Then the
loop that counts down is perfectly complete from `rels n` to `relOut`. -/
theorem repeatDown {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
    {Out : OracleBundle} {R StmtOut : Type} (n : ℕ) {q : m.Tree}
    {body : (k : Fin n) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)}
    {tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q}
    (rels : (k : ℕ) → Set ((T k × (B k).Data) × W k)) {relOut : Set ((StmtOut × Out.Data) × R)}
    (hbody : ∀ k : Fin n, PerfectlyComplete (body k) (rels (k + 1)) (rels k))
    (htail : PerfectlyComplete tail (rels 0) relOut) :
    PerfectlyComplete (Choreo.repeatDown n body tail) (rels n) relOut := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact bind (s₁ := body (Fin.last n)) (s₂ := Choreo.repeatDown n (fun k => body k.castSucc) tail)
      (hbody (Fin.last n)) (ih fun k => hbody k.castSucc)

end PerfectlyComplete

end Interactive.Choreo
