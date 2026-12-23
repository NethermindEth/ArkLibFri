/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Draw

/-!
# The distribution of a joint run

`Choreo.withDraw_jointRunAux_bindPath` computes the joint run of a composition when the challenges
are drawn with a given sampler. This module states it for uniform challenges and extends it to
loops. The statements are equalities of programs that sample coins and challenges, so the two sides
have the same distribution.

## Main definitions

* `Choreo.LoopState`: what a round of a loop starts from.
* `Choreo.runRounds`, `Choreo.runRoundsDown`: the joint runs of the rounds of a loop, one after the
  other.
* `Choreo.splitLoop`, `Choreo.splitLoopDown`: a transcript of a loop, split into the transcripts of
  its rounds and of its tail.

## Main statements

* `Choreo.withDraw_uniformDraw_message`, `Choreo.withDraw_uniformDraw_oracle`,
  `Choreo.withDraw_uniformDraw_challenge`, `Choreo.withDraw_uniformDraw_drawRootChal`: a joint run
  under uniform challenges, one step at a time.
* `Choreo.withDraw_uniformDraw_bindPath`: the joint run of a composition under uniform challenges.
* `Choreo.withDraw_repeatUp`, `Choreo.withDraw_repeatDown`: the joint run of a loop is the joint
  runs of its rounds, followed by that of its tail.
* `Choreo.runRounds_succ_front`: the rounds of a loop, with the first round in front.

## Implementation notes

The loop laws take a sampler for each round and one for the tail, combined with
`Choreo.repeatNodes` or `Choreo.repeatDownNodes`. For uniform challenges, rewrite with
`Choreo.uniformDraw_repeatProtocolSpec` or `Choreo.uniformDraw_repeatDownProtocolSpec` first.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM OracleComp

/-! ### Programs under a challenge sampler -/

section steps

variable {α β : Type} {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- `withDraw` commutes with `bind`. -/
theorem withDraw_bind {p : FreeM P Unit} (draw : Sampler roles p)
    (oa : OracleComp (unifSpec + challengeSpec roles p) α)
    (f : α → OracleComp (unifSpec + challengeSpec roles p) β) :
    withDraw draw (oa >>= f) = withDraw draw oa >>= fun a => withDraw draw (f a) :=
  simulateQ_bind _ _ _

/-- `withDraw` of a constant program. -/
theorem withDraw_pure {p : FreeM P Unit} (draw : Sampler roles p) (a : α) :
    withDraw draw (pure a) = pure a :=
  simulateQ_pure _ _

/-- A program that samples only coins does not depend on the challenge sampler. -/
theorem withDraw_liftUnif {m : Mode} {p : m.Tree} (draw : Sampler m.roles p) (oa : ProbComp α) :
    withDraw draw (liftUnif oa) = oa :=
  (QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' unifSpec)
    (fun q => simulateQ_spec_query _ (Sum.inl q)) oa).trans (simulateQ_id' _)

/-- A program of a child protocol runs with the part of the sampler that belongs to the child. -/
theorem withDraw_liftChalChild {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : Sampler roles (.liftBind a next)) (b : P.B a)
    (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    withDraw draw (simulateQ (liftChalChild roles b) oa) =
      withDraw (fun c => draw (ChallengeNode.child b c)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by
    rcases t with q | c
    · exact simulateQ_spec_query _ (Sum.inl q)
    · exact simulateQ_spec_query _ (Sum.inr (ChallengeNode.child b c))) oa

variable {X C : Type}

/-- After a message, the rest runs with the uniform sampler of the rest. -/
theorem withDraw_uniformDraw_message {rest : X → OracleProtocolSpec}
    [∀ x, HasUniformChallenges (rest x)] (x : X)
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles (rest x)) α) :
    withDraw (roles := oracleRoles) (uniformDraw (OracleProtocolSpec.message X rest))
      (simulateQ (liftChalMessage .oracle x) oa) = withDraw (uniformDraw (rest x)) oa :=
  withDraw_liftChalChild (roles := oracleRoles) (a := .message X) (next := rest) _ x oa

variable {rest : OracleProtocolSpec} [HasUniformChallenges rest]

/-- After an oracle message, the rest runs with the uniform sampler of the rest. -/
theorem withDraw_uniformDraw_oracle {I : OracleInterface X}
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    withDraw (roles := oracleRoles) (uniformDraw (OracleProtocolSpec.oracle X I rest))
      (simulateQ liftChalOracle oa) = withDraw (uniformDraw rest) oa :=
  withDraw_liftChalChild (roles := oracleRoles) (a := .oracle X I) (next := fun _ => rest) _ () oa

variable [SampleableType C]

/-- After a challenge, the rest runs with the uniform sampler of the rest. -/
theorem withDraw_uniformDraw_challenge
    (oa : OracleComp (unifSpec + challengeSpec oracleRoles rest) α) :
    withDraw (roles := oracleRoles) (uniformDraw (OracleProtocolSpec.challenge C rest))
      (simulateQ (liftChalChallenge .oracle) oa) = withDraw (uniformDraw rest) oa :=
  withDraw_liftChalChild (roles := oracleRoles) (a := .challenge C) (next := fun _ => rest) _ () oa

/-- The challenge at the root of a protocol is uniform. -/
theorem withDraw_uniformDraw_drawRootChal :
    withDraw (roles := oracleRoles) (uniformDraw (OracleProtocolSpec.challenge C rest))
      (drawRootChal .oracle) = ($ᵗ C) :=
  simulateQ_spec_query (QueryImpl.id' unifSpec +
      (⟨uniformDraw (OracleProtocolSpec.challenge C rest)⟩ :
        QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest)) ProbComp))
    (Sum.inr ⟨.inl ⟨⟩, rfl⟩)

end steps

/-! ### Uniform challenges -/

/-- **The joint run of a composition under uniform challenges** is the joint run of `s₁` under
uniform challenges, followed by that of `s₂`. -/
theorem withDraw_uniformDraw_bindPath {c : OracleScope} {Mid Out : OracleBundle}
    {P Q R StmtMid StmtOut : Type}
    {p₁ : OracleProtocolSpec} {p₂ : Path p₁ → OracleProtocolSpec} [HasUniformChallenges p₁]
    [∀ path, HasUniformChallenges (p₂ path)]
    (s₁ : Choreo .oracle c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    (pState : P) (d : c.bundle.Data) (ok : Bool) :
    withDraw (uniformDraw (p₁.append p₂)) ((s₁.bindPath s₂).jointRunAux pState d ok) = (do
      let o₁ ← withDraw (uniformDraw p₁) (s₁.jointRunAux pState d ok)
      let o₂ ← withDraw (uniformDraw (p₂ o₁.1.path))
        ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2 o₁.2.2.isSome)
      pure ⟨Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2⟩) := by
  rw [uniformDraw_append]
  exact withDraw_jointRunAux_bindPath _ _ s₁ s₂ pState d ok

/-! ### Loops that count up -/

section repeatUp

variable {m : Mode} {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- The transcripts of the rounds and of the tail in a transcript of a loop. -/
def splitLoop : (n : ℕ) → {q : m.Tree} → Generic.Transcript m.roles (repeatProtocolSpec p n q) →
    ((i : Fin n) → Generic.Transcript m.roles (p i)) × Generic.Transcript m.roles q
  | 0, _, tr => (fun i => i.elim0, tr)
  | n + 1, q, tr =>
      let t := splitLoop n (q := FreeM.append (p n) fun _ => q) tr
      let u := Generic.Transcript.split (p n) (fun _ => q) t.2
      (Fin.snoc (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) t.1 u.1, u.2)

/-- What round `i` of a loop starts from: the statement, the oracle data, the prover's state and the
running verdict. -/
abbrev LoopState (T : ℕ → Type) (B : ℕ → OracleBundle) (W : ℕ → Type) (i : ℕ) : Type :=
  ((T i × (B i).Data) × W i) × Bool

/-- The joint runs of the rounds `0, …, n - 1` of a loop, one after the other. The challenges of
round `i` are drawn with `draw i`. The result is the transcript of each round and what the last
round hands on. -/
def runRounds : (n : ℕ) → (draw : (i : Fin n) → Sampler m.roles (p i)) →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    LoopState T B W 0 →
    ProbComp (((i : Fin n) → Generic.Transcript m.roles (p i)) × LoopState T B W n)
  | 0, _, _, s => pure (fun i => i.elim0, s)
  | n + 1, draw, body, s => do
      let r ← runRounds n (fun i => draw i.castSucc) (fun i => body i.castSucc) s
      let o ← withDraw (draw (Fin.last n))
        ((body (Fin.last n) r.2.1.1.1).jointRunAux r.2.1.2 r.2.1.1.2 r.2.2)
      pure (Fin.snoc (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) r.1 o.1,
        (o.2.1, o.2.2.isSome))

/-- **The joint run of `repeatUp`.** Draw the challenges of round `i` with `draw i` and those of the
tail with `drawq`. The joint run of the loop, with its transcript split into rounds, is the joint
runs of the rounds followed by that of the tail. -/
theorem withDraw_repeatUp : (n : ℕ) → {q : m.Tree} →
    (draw : (i : Fin n) → Sampler m.roles (p i)) → (drawq : Sampler m.roles q) →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q) →
    (x : T 0) → (w : W 0) → (d : (B 0).Data) → (ok : Bool) →
    (fun o => (splitLoop n o.1, o.2)) <$> withDraw (repeatNodes n q draw drawq)
        ((repeatUp n body tail x).jointRunAux w d ok) = (do
      let r ← runRounds n draw body (((x, d), w), ok)
      let o ← withDraw drawq ((tail r.2.1.1.1).jointRunAux r.2.1.2 r.2.1.1.2 r.2.2)
      pure ((r.1, o.1), o.2))
  | 0, _, _, _, _, _, _, _, _, _ => by
      simp only [runRounds, LawfulMonad.pure_bind, map_eq_bind_pure_comp]
      rfl
  | n + 1, q, draw, drawq, body, tail, x, w, d, ok => by
      have ih := withDraw_repeatUp n (fun i => draw i.castSucc)
        (combineDraw m.roles (p n) (fun _ => q) (draw (Fin.last n)) fun _ => drawq)
        (fun i => body i.castSucc) (fun x => (body (Fin.last n) x).bind tail) x w d ok
      have h := congrArg (fun z => (fun o : (((i : Fin n) → Generic.Transcript m.roles (p i)) ×
          Generic.Transcript m.roles (FreeM.append (p n) fun _ => q)) ×
          (((StmtOut × Out.Data) × R) × Option (StmtOut × Out.Data)) =>
        ((Fin.snoc (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) o.1.1
          (Generic.Transcript.split (p n) (fun _ => q) o.1.2).1,
          (Generic.Transcript.split (p n) (fun _ => q) o.1.2).2), o.2)) <$> z) ih
      rw [Functor.map_map] at h
      refine h.trans ?_
      simp only [bind, withDraw_jointRunAux_bindPath, runRounds, _root_.map_bind, bind_assoc,
        LawfulMonad.pure_bind, LawfulApplicative.map_pure, Generic.Transcript.split_append]
      rfl

/-- `Fin.cons_snoc_eq_snoc_cons` for families of types. -/
private theorem snoc_cons_dep {n : ℕ} {α : Fin (n + 2) → Type} (a : α 0)
    (q : (i : Fin n) → α i.castSucc.succ) (b : α (Fin.last (n + 1))) :
    (Fin.snoc (α := α) (Fin.cons (α := fun i => α i.castSucc) a q) b : (i : Fin (n + 2)) → α i) =
      Fin.cons (α := α) a (Fin.snoc (α := fun i => α i.succ) q b) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.snoc_castSucc (α := α) b (Fin.cons (α := fun i => α i.castSucc) a q) 0
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (Fin.snoc_last (α := α) b (Fin.cons (α := fun i => α i.castSucc) a q)).trans
        (Fin.snoc_last (α := fun i => α i.succ) b q).symm
    · exact (Fin.snoc_castSucc (α := α) b (Fin.cons (α := fun i => α i.castSucc) a q) j.succ).trans
        (Fin.snoc_castSucc (α := fun i => α i.succ) b q j).symm

/-- **The first round in front.** `runRounds (n + 1)` runs round `0` and then the other `n` rounds,
which are a loop over the families shifted by one. For scripts the corresponding equation would need
a cast (see `Repeat.lean`). -/
theorem runRounds_succ_front {m : Mode} : (n : ℕ) → {T : ℕ → Type} → {B : ℕ → OracleBundle} →
    {W : ℕ → Type} → {p : ℕ → m.Tree} →
    (draw : (i : Fin (n + 1)) → Sampler m.roles (p i)) →
    (body : (i : Fin (n + 1)) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (s : LoopState T B W 0) →
    runRounds (n + 1) draw body s = (do
      let o ← withDraw (draw 0) ((body 0 s.1.1.1).jointRunAux s.1.2 s.1.1.2 s.2)
      let r ← runRounds n (T := fun i => T (i + 1)) (B := fun i => B (i + 1))
        (W := fun i => W (i + 1)) (p := fun i => p (i + 1)) (fun i => draw i.succ)
        (fun i => body i.succ) (o.2.1, o.2.2.isSome)
      pure (Fin.cons (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) o.1 r.1, r.2))
  | 0, _, _, _, _, draw, body, s => by
      simp only [runRounds, LawfulMonad.pure_bind]
      refine bind_congr fun o => congrArg pure (Prod.ext (funext fun i => ?_) rfl)
      exact Fin.cases rfl (fun i => i.elim0) i
  | n + 1, _, _, _, p, draw, body, s => by
      have ih := runRounds_succ_front n (fun i => draw i.castSucc) (fun i => body i.castSucc) s
      rw [runRounds, ih]
      simp only [runRounds, bind_assoc, LawfulMonad.pure_bind]
      refine bind_congr fun o => bind_congr fun r => bind_congr fun o' => ?_
      exact congrArg pure (Prod.ext (snoc_cons_dep
        (α := fun i : Fin (n + 2) => Generic.Transcript m.roles (p i)) o.1 r.1 o'.1) rfl)

end repeatUp

/-! ### Loops that count down -/

section repeatDown

variable {m : Mode} {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- The transcripts of the rounds and of the tail in a transcript of a loop that counts down. -/
def splitLoopDown : (n : ℕ) → {q : m.Tree} →
    Generic.Transcript m.roles (repeatDownProtocolSpec p n q) →
    ((k : Fin n) → Generic.Transcript m.roles (p k)) × Generic.Transcript m.roles q
  | 0, _, tr => (fun i => i.elim0, tr)
  | n + 1, q, tr =>
      let u := Generic.Transcript.split (p n) (fun _ => repeatDownProtocolSpec p n q) tr
      let t := splitLoopDown n u.2
      (Fin.snoc (α := fun k : Fin (n + 1) => Generic.Transcript m.roles (p k)) t.1 u.1, t.2)

/-- The joint runs of the rounds `n - 1, …, 0` of a loop that counts down, one after the other. -/
def runRoundsDown : (n : ℕ) → (draw : (k : Fin n) → Sampler m.roles (p k)) →
    (body : (k : Fin n) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    LoopState T B W n →
    ProbComp (((k : Fin n) → Generic.Transcript m.roles (p k)) × LoopState T B W 0)
  | 0, _, _, s => pure (fun i => i.elim0, s)
  | n + 1, draw, body, s => do
      let o ← withDraw (draw (Fin.last n))
        ((body (Fin.last n) s.1.1.1).jointRunAux s.1.2 s.1.1.2 s.2)
      let r ← runRoundsDown n (fun k => draw k.castSucc) (fun k => body k.castSucc)
        (o.2.1, o.2.2.isSome)
      pure (Fin.snoc (α := fun k : Fin (n + 1) => Generic.Transcript m.roles (p k)) r.1 o.1, r.2)

/-- **The joint run of `repeatDown`.** It is the analog of `withDraw_repeatUp` for a loop that
counts down. -/
theorem withDraw_repeatDown : (n : ℕ) → {q : m.Tree} →
    (draw : (k : Fin n) → Sampler m.roles (p k)) → (drawq : Sampler m.roles q) →
    (body : (k : Fin n) → T (k + 1) →
      Choreo m (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    (tail : T 0 → Choreo m (.base (B 0)) Out (W 0) R StmtOut q) →
    (x : T n) → (w : W n) → (d : (B n).Data) → (ok : Bool) →
    (fun o => (splitLoopDown n o.1, o.2)) <$> withDraw (repeatDownNodes n q draw drawq)
        ((repeatDown n body tail x).jointRunAux w d ok) = (do
      let r ← runRoundsDown n draw body (((x, d), w), ok)
      let o ← withDraw drawq ((tail r.2.1.1.1).jointRunAux r.2.1.2 r.2.1.1.2 r.2.2)
      pure ((r.1, o.1), o.2))
  | 0, _, _, _, _, _, _, _, _, _ => by
      simp only [runRoundsDown, LawfulMonad.pure_bind, map_eq_bind_pure_comp]
      rfl
  | n + 1, q, draw, drawq, body, tail, x, w, d, ok => by
      have ih := withDraw_repeatDown n (q := q) (fun k => draw k.castSucc) drawq
        (fun k => body k.castSucc) tail
      change _ <$> withDraw (combineDraw m.roles (p n) (fun _ => repeatDownProtocolSpec p n q)
        (draw (Fin.last n)) fun _ => repeatDownNodes n q (fun k => draw k.castSucc) drawq)
        (((body (Fin.last n) x).bind
          (repeatDown n (fun k => body k.castSucc) tail)).jointRunAux w d ok) = _
      simp only [bind, withDraw_jointRunAux_bindPath, runRoundsDown, bind_assoc,
        LawfulMonad.pure_bind]
      refine (_root_.map_bind _ _ _).trans (bind_congr fun o => ?_)
      have h := congrArg (fun z => (fun r : (((k : Fin n) → Generic.Transcript m.roles (p k)) ×
          Generic.Transcript m.roles q) × (((StmtOut × Out.Data) × R) ×
            Option (StmtOut × Out.Data)) =>
        ((Fin.snoc (α := fun k : Fin (n + 1) => Generic.Transcript m.roles (p k)) r.1.1 o.1,
          r.1.2), r.2)) <$> z) (ih o.2.1.1.1 o.2.1.2 o.2.1.1.2 o.2.2.isSome)
      simp only [Functor.map_map, _root_.map_bind, LawfulApplicative.map_pure] at h
      refine Eq.trans ?_ h
      refine (_root_.map_bind _ _ _).trans ?_
      rw [map_eq_bind_pure_comp]
      refine bind_congr fun o₂ => ?_
      refine (LawfulApplicative.map_pure _ _).trans ?_
      simp only [Function.comp, splitLoopDown, Generic.Transcript.split_append]

end repeatDown

end Interactive.Choreo
