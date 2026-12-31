/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Composition
public import ArkLib.Interactive.Choreo.Draw

/-! # Joint runs of scripts with drawn challenges

`Choreo.jointRunAux` runs a script with its challenges as oracle queries. This file answers them
by a family of samplers, which gives a probabilistic computation, and computes that computation
by recursion on the script.

The file is generic: it does not mention ZOOK. It is here until its place in
`ArkLib/Interactive/Choreo` is settled.

## Main definitions

* `Choreo.drawImpl`: the handler that answers coin queries by coins and challenge queries by a
  family of samplers.
* `Choreo.drawnRunAux`: the joint run from a point inside a script under that handler.

## Main statements

* `Choreo.drawnRunAux_finish`, `drawnRunAux_send_oracle`, `drawnRunAux_sendOracle`,
  `drawnRunAux_challenge_oracle`, `drawnRunAux_proverUpdate`, `drawnRunAux_verifierRun` and the
  plain-mode forms: the drawn run of each step.
* `Choreo.drawnRunAux_bindPath`: the drawn run of a composition is the drawn run of the first
  script followed by that of the second, as an equality of probabilistic computations.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction OracleComp OracleSpec PFunctor FreeM Interaction.TwoParty.Lens

variable {Out : OracleBundle} {Q StmtOut : Type} {c : OracleScope}

/-- A sampler for each challenge of a protocol, in either mode. -/
abbrev ModeDraw (m : Mode) (p : m.Tree) : Type :=
  (ch : ChallengeNode m.roles p) → ProbComp (challengeSpec m.roles p ch)

/-- The handler that answers coin queries by coins and challenge queries by `draw`. -/
abbrev drawImpl {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0) {p : FreeM P Unit}
    (draw : (ch : ChallengeNode roles p) → ProbComp (challengeSpec roles p ch)) :
    QueryImpl (unifSpec + challengeSpec roles p) ProbComp :=
  QueryImpl.id' unifSpec + QueryImpl.mk draw

/-- The joint run from a point inside a script, with the challenges drawn by `draw`. -/
def drawnRunAux {m : Mode} {P : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p)
    (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data) (ok : Bool) :
    ProbComp (Outcome m.roles p (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data)) :=
  simulateQ (drawImpl m.roles draw) (s.jointRunAux pState d ok)

/-- Prover coins run unchanged under a draw handler. -/
theorem simulateQ_drawImpl_liftUnif {m : Mode} {p : m.Tree} (draw : ModeDraw m p) {α : Type}
    (comp : ProbComp α) :
    simulateQ (drawImpl m.roles draw) (liftUnif (m := m) (p := p) comp) = comp := by
  unfold liftUnif
  conv_rhs => rw [← simulateQ_id' comp]
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => by simp [liftUnifImpl, drawImpl]) comp

/-- A sub-run below a move, under a draw handler, is the sub-run under the draws of the subtree. -/
theorem simulateQ_drawImpl_liftChalChild {P : PFunctor.{1, 0}}
    (roles : PFunctor.Lens P rolePoly0) {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : (ch : ChallengeNode roles (.liftBind a next)) →
      ProbComp (challengeSpec roles (.liftBind a next) ch))
    (b : P.B a) {α : Type} (oa : OracleComp (unifSpec + challengeSpec roles (next b)) α) :
    simulateQ (drawImpl roles draw) (simulateQ (liftChalChild roles b) oa) =
      simulateQ (drawImpl roles (childDraw roles a next draw b)) oa :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply
    (fun t => by
      rcases t with q | ch
      · simp only [liftChalChild]
        rfl
      · simp only [liftChalChild]
        exact (simulateQ_spec_query (drawImpl roles draw) _).trans rfl) oa

/-- `simulateQ_drawImpl_liftUnif` in oracle mode, with the roles unfolded. -/
theorem simulateQ_drawImpl_liftUnif_oracle {p : OracleProtocolSpec} (draw : ModeDraw .oracle p)
    {α : Type} (comp : ProbComp α) :
    simulateQ (drawImpl oracleRoles draw) (liftUnif (m := .oracle) (p := p) comp) = comp :=
  simulateQ_drawImpl_liftUnif (m := .oracle) draw comp

/-- `simulateQ_drawImpl_liftUnif` in plain mode, with the roles unfolded. -/
theorem simulateQ_drawImpl_liftUnif_plain {p : ProtocolSpec} (draw : ModeDraw .plain p)
    {α : Type} (comp : ProbComp α) :
    simulateQ (drawImpl plainRoles draw) (liftUnif (m := .plain) (p := p) comp) = comp :=
  simulateQ_drawImpl_liftUnif (m := .plain) draw comp

variable {P : Type}

/-- The drawn run of a leaf. -/
theorem drawnRunAux_finish {m : Mode} (outputOracles : OracleMap c.bundle Out)
    (decision : VerifierComp c StmtOut) (draw : ModeDraw m (.pure ())) (q : Q)
    (d : c.bundle.Data) (ok : Bool) :
    drawnRunAux (finish (m := m) outputOracles decision) draw q d ok =
      pure ⟨⟨⟩, (((decision.eval d).2, outputOracles.f d), q),
        if ok && (decision.eval d).1.all VerifierCheck.holds then
          some ((decision.eval d).2, outputOracles.f d) else none⟩ := by
  simp [drawnRunAux, jointRunAux_finish]

/-- The drawn run of a public message in oracle mode: the prover samples the message, and the rest
runs with the draws of the subtree. -/
theorem drawnRunAux_send_oracle {X : Type} {P' : X → Type} {rest : X → OracleProtocolSpec}
    (msg : P → c.bundle.Data → ProbComp ((x : X) × P' x))
    (k : (x : X) → Choreo .oracle c Out (P' x) Q StmtOut (rest x))
    (draw : ModeDraw .oracle (OracleProtocolSpec.message X rest)) (pState : P) (d : c.bundle.Data)
    (ok : Bool) :
    drawnRunAux (send (m := .oracle) X msg k) draw pState d ok = (do
      let xp ← msg pState d
      let res ← drawnRunAux (k xp.1) (childDraw oracleRoles (OraclePos.message X) rest draw xp.1)
        xp.2 d ok
      pure ⟨⟨xp.1, res.1⟩, res.2.1, res.2.2⟩) := by
  simp only [drawnRunAux, jointRunAux, simulateQ_bind, simulateQ_pure, Mode.roles,
    simulateQ_drawImpl_liftUnif_oracle, liftChalMessage, simulateQ_drawImpl_liftChalChild]

/-- The drawn run of a public message in plain mode. -/
theorem drawnRunAux_send_plain {X : Type} {P' : X → Type} {rest : X → ProtocolSpec}
    (msg : P → c.bundle.Data → ProbComp ((x : X) × P' x))
    (k : (x : X) → Choreo .plain c Out (P' x) Q StmtOut (rest x))
    (draw : ModeDraw .plain (ProtocolSpec.message X rest)) (pState : P) (d : c.bundle.Data)
    (ok : Bool) :
    drawnRunAux (send (m := .plain) X msg k) draw pState d ok = (do
      let xp ← msg pState d
      let res ← drawnRunAux (k xp.1) (childDraw plainRoles (PlainPos.message X) rest draw xp.1)
        xp.2 d ok
      pure ⟨⟨xp.1, res.1⟩, res.2.1, res.2.2⟩) := by
  simp only [drawnRunAux, jointRunAux, simulateQ_bind, simulateQ_pure, Mode.roles,
    simulateQ_drawImpl_liftUnif_plain, liftChalMessage, simulateQ_drawImpl_liftChalChild]

/-- The drawn run of an oracle message: the message joins the oracle data. -/
theorem drawnRunAux_sendOracle (X : Type) (I : OracleInterface X) {P' : Type}
    {rest : OracleProtocolSpec} (msg : P → c.bundle.Data → ProbComp (X × P'))
    (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
      Choreo .oracle (.extend c (OracleBundle.of X I)) Out P' Q StmtOut rest)
    (draw : ModeDraw .oracle (OracleProtocolSpec.oracle X I rest)) (pState : P)
    (d : c.bundle.Data) (ok : Bool) :
    drawnRunAux (sendOracle X I msg k) draw pState d ok = (do
      let xp ← msg pState d
      let res ← drawnRunAux (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (childDraw oracleRoles (.oracle X I) (fun _ => rest) draw ()) xp.2 (d, xp.1) ok
      pure ⟨⟨xp.1, res.1⟩, res.2.1, res.2.2⟩) := by
  simp only [drawnRunAux, jointRunAux, simulateQ_bind, simulateQ_pure, Mode.roles,
    simulateQ_drawImpl_liftUnif_oracle, liftChalOracle, simulateQ_drawImpl_liftChalChild]

/-- The drawn run of a challenge in oracle mode: the root draw, then the rest with the draws of the
subtree. -/
theorem drawnRunAux_challenge_oracle {C : Type} {rest : OracleProtocolSpec}
    (k : C → Choreo .oracle c Out P Q StmtOut rest)
    (draw : ModeDraw .oracle (OracleProtocolSpec.challenge C rest)) (pState : P) (d : c.bundle.Data)
    (ok : Bool) :
    drawnRunAux (challenge (m := .oracle) C k) draw pState d ok = (do
      let ch ← rootDraw oracleRoles (OraclePos.challenge C) (fun _ => rest) draw rfl
      let res ← drawnRunAux (k ch)
        (childDraw oracleRoles (OraclePos.challenge C) (fun _ => rest) draw ()) pState d ok
      pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩) := by
  simp only [drawnRunAux, jointRunAux, simulateQ_bind, simulateQ_pure, Mode.roles,
    liftChalChallenge, simulateQ_drawImpl_liftChalChild]
  congr 1
  exact (simulateQ_spec_query (drawImpl oracleRoles draw) _).trans rfl

/-- The drawn run of a challenge in plain mode. -/
theorem drawnRunAux_challenge_plain {C : Type} {rest : ProtocolSpec}
    (k : C → Choreo .plain c Out P Q StmtOut rest)
    (draw : ModeDraw .plain (ProtocolSpec.challenge C rest)) (pState : P) (d : c.bundle.Data)
    (ok : Bool) :
    drawnRunAux (challenge (m := .plain) C k) draw pState d ok = (do
      let ch ← rootDraw plainRoles (PlainPos.challenge C) (fun _ => rest) draw rfl
      let res ← drawnRunAux (k ch)
        (childDraw plainRoles (PlainPos.challenge C) (fun _ => rest) draw ()) pState d ok
      pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩) := by
  simp only [drawnRunAux, jointRunAux, simulateQ_bind, simulateQ_pure, Mode.roles,
    liftChalChallenge, simulateQ_drawImpl_liftChalChild]
  congr 1
  exact (simulateQ_spec_query (drawImpl plainRoles draw) _).trans rfl

/-- The drawn run of a prover step. -/
theorem drawnRunAux_proverUpdate {m : Mode} {P' : Type} {p : m.Tree}
    (step : P → c.bundle.Data → ProbComp P') (k : Choreo m c Out P' Q StmtOut p)
    (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data) (ok : Bool) :
    drawnRunAux (proverUpdate step k) draw pState d ok =
      (step pState d >>= fun p' => drawnRunAux k draw p' d ok) := by
  simp only [drawnRunAux, jointRunAux_proverUpdate, simulateQ_bind, simulateQ_drawImpl_liftUnif]

/-- The drawn run of a verifier step: its checks join the running verdict. -/
theorem drawnRunAux_verifierRun {m : Mode} {α : Type} {p : m.Tree}
    (prog : VerifierComp c α) (k : α → Choreo m c Out P Q StmtOut p)
    (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data) (ok : Bool) :
    drawnRunAux (verifierRun prog k) draw pState d ok =
      drawnRunAux (k (prog.eval d).2) draw pState d
        (ok && (prog.eval d).1.all VerifierCheck.holds) := by
  simp only [drawnRunAux, jointRunAux_verifierRun]

/-- The drawn run of a named check: the check joins the running verdict. -/
theorem drawnRunAux_check {m : Mode} {p : m.Tree} (name : String) (ok : Bool)
    (k : Choreo m c Out P Q StmtOut p) (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data)
    (okSoFar : Bool) :
    drawnRunAux (check name ok k) draw pState d okSoFar =
      drawnRunAux k draw pState d (okSoFar && ok) := by
  simp only [drawnRunAux, jointRunAux_check]

/-- **The joint run of a composition, as a distribution.** The drawn run of `s₁.bindPath s₂` runs
`s₁` with the draws of the prefix, then `s₂` on the path of `s₁`'s transcript with the draws of the
suffix, from the output statement, output oracle data and final state of `s₁`. The transcript is
the append of the two transcripts, and the prover output and the verdict are those of `s₂`.
`Choreo.mem_support_jointRunAux_bindPath_iff` is the statement on supports. -/
theorem drawnRunAux_bindPath : {m : Mode} → {c : OracleScope} → {Mid Out : OracleBundle} →
    {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} → {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (draw : ModeDraw m (FreeM.append p₁ p₂)) → (pState : P) → (d : c.bundle.Data) →
    (ok : Bool) →
    drawnRunAux (s₁.bindPath s₂) draw pState d ok = (do
      let o₁ ← drawnRunAux s₁ (prefixDraw m.roles p₁ p₂ draw) pState d ok
      let o₂ ← drawnRunAux (s₂ o₁.1.path o₁.2.1.1.1)
        (suffixDraw m.roles p₁ p₂ draw o₁.1.path) o₁.2.1.2 o₁.2.1.1.2 o₁.2.2.isSome
      pure ⟨Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2⟩)
  | _, _, _, _, _, _, _, _, _, _, _, .finish oo dec, s₂, draw, q, d, ok => by
      simp only [bindPath, drawnRunAux_verifierRun, drawnRunAux_finish, LawfulMonad.pure_bind]
      simp only [drawnRunAux, jointRunAux_mapBundle]
      cases ok && (VerifierComp.eval d dec).1.all VerifierCheck.holds <;>
        exact (_root_.bind_pure _).symm
  | .oracle, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_send_oracle, bind_assoc]
      refine bind_congr fun xp => ?_
      rw [drawnRunAux_bindPath (k xp.1) (fun path => s₂ ⟨xp.1, path⟩)]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, .send X msg k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_send_plain, bind_assoc]
      refine bind_congr fun xp => ?_
      rw [drawnRunAux_bindPath (k xp.1) (fun path => s₂ ⟨xp.1, path⟩)]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
  | .oracle, c, _, _, _, _, _, _, _, _, _, .sendOracle X I msg k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_sendOracle, bind_assoc]
      refine bind_congr fun xp => ?_
      rw [drawnRunAux_bindPath (k _) (fun path => s₂ ⟨⟨⟩, path⟩)]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
  | .oracle, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_challenge_oracle, bind_assoc]
      refine bind_congr fun ch => ?_
      rw [drawnRunAux_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩)]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
  | .plain, _, _, _, _, _, _, _, _, _, _, .challenge C k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_challenge_plain, bind_assoc]
      refine bind_congr fun ch => ?_
      rw [drawnRunAux_bindPath (k ch) (fun path => s₂ ⟨⟨⟩, path⟩)]
      simp only [bind_assoc, LawfulMonad.pure_bind]
      rfl
  | _, _, _, _, _, _, _, _, _, _, _, .proverUpdate step k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_proverUpdate, bind_assoc]
      refine bind_congr fun p' => ?_
      exact drawnRunAux_bindPath k s₂ draw p' d ok
  | _, _, _, _, _, _, _, _, _, _, _, .verifierRun prog k, s₂, draw, pState, d, ok => by
      simp only [bindPath, drawnRunAux_verifierRun]
      exact drawnRunAux_bindPath _ s₂ draw pState d _

end Interactive.Choreo
