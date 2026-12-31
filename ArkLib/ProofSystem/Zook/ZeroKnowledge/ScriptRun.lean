/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.DrawnRun

/-! # The honest run of a script

The joint run of a script returns the transcript, the prover's output and the verifier's verdict.
The prover's output claim is the claim that `Choreo.eval` reads from the transcript, so the run is
determined by the transcript and the prover's final state. This file names that part of the run
and computes it for a composition.

The file is generic: it does not mention ZOOK. It is here until its place in
`ArkLib/Interactive/Choreo` is settled.

## Main definitions

* `Choreo.coreRun`: the transcript and the prover's final state of a drawn run.
* `Choreo.scriptRun`: the core run of an oracle script with uniform challenges.

## Main statements

* `Choreo.map_drawnRunAux`: the transcript and the prover's output of a drawn run do not depend on
  the running verdict, and the output claim is `Choreo.evalClaim` of the transcript.
* `Choreo.coreRun_bindPath`, `Choreo.scriptRun_bind`: the core run of a composition.
* `Choreo.childDraw_uniformDraw_message` and its companions: the uniform draws below a move.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction OracleComp OracleSpec PFunctor FreeM Interaction.TwoParty.Lens

/-- The transcript and the prover's final state of a drawn run. -/
def coreRun {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (s : Choreo m c Out P Q StmtOut p) (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data) :
    ProbComp (Generic.Transcript m.roles p × Q) :=
  (fun o => (o.1, o.2.1.2)) <$> drawnRunAux s draw pState d true

/-- The transcript and the prover's output of a drawn run do not depend on the running verdict,
and the output claim is the claim that `eval` reads from the transcript. -/
theorem map_drawnRunAux : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    (draw : ModeDraw m p) → (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    (fun o => (o.1, o.2.1)) <$> drawnRunAux s draw pState d ok =
      (fun r => (r.1, (s.evalClaim d r.1, r.2))) <$> coreRun s draw pState d
  | _, _, _, _, _, _, _, .finish oo dec, draw, q, d, ok => by
      simp only [coreRun, drawnRunAux_finish]
      rfl
  | .oracle, _, _, _, _, _, _, .send X msg k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_send_oracle, _root_.map_bind, LawfulMonad.bind_pure_comp]
      refine bind_congr fun xp => ?_
      have ih := map_drawnRunAux (k xp.1) (childDraw oracleRoles (.message X) _ draw xp.1) xp.2 d
        ok
      simp only [coreRun, Functor.map_map] at ih
      have h := congrArg (Functor.map (fun r : _ × _ =>
        ((⟨xp.1, r.1⟩ : Generic.Transcript oracleRoles (OracleProtocolSpec.message X _)), r.2))) ih
      simp only [Functor.map_map] at h ⊢
      exact h
  | .plain, _, _, _, _, _, _, .send X msg k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_send_plain, _root_.map_bind, LawfulMonad.bind_pure_comp]
      refine bind_congr fun xp => ?_
      have ih := map_drawnRunAux (k xp.1) (childDraw plainRoles (.message X) _ draw xp.1) xp.2 d
        ok
      simp only [coreRun, Functor.map_map] at ih
      have h := congrArg (Functor.map (fun r : _ × _ =>
        ((⟨xp.1, r.1⟩ : Generic.Transcript plainRoles (ProtocolSpec.message X _)), r.2))) ih
      simp only [Functor.map_map] at h ⊢
      exact h
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_sendOracle, _root_.map_bind, LawfulMonad.bind_pure_comp]
      refine bind_congr fun xp => ?_
      have ih := map_drawnRunAux (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (childDraw oracleRoles (.oracle X I) (fun _ => _) draw ()) xp.2 (d, xp.1) ok
      simp only [coreRun, Functor.map_map] at ih
      have h := congrArg (Functor.map (fun r : _ × _ =>
        ((⟨xp.1, r.1⟩ : Generic.Transcript oracleRoles (OracleProtocolSpec.oracle X I _)), r.2))) ih
      simp only [Functor.map_map] at h ⊢
      exact h
  | .oracle, _, _, _, _, _, _, .challenge C k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_challenge_oracle, _root_.map_bind, LawfulMonad.bind_pure_comp]
      refine bind_congr fun ch => ?_
      have ih := map_drawnRunAux (k ch) (childDraw oracleRoles (.challenge C) (fun _ => _) draw ())
        pState d ok
      simp only [coreRun, Functor.map_map] at ih
      have h := congrArg (Functor.map (fun r : _ × _ =>
        ((⟨ch, r.1⟩ : Generic.Transcript oracleRoles (OracleProtocolSpec.challenge C _)), r.2))) ih
      simp only [Functor.map_map] at h ⊢
      exact h
  | .plain, _, _, _, _, _, _, .challenge C k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_challenge_plain, _root_.map_bind, LawfulMonad.bind_pure_comp]
      refine bind_congr fun ch => ?_
      have ih := map_drawnRunAux (k ch) (childDraw plainRoles (.challenge C) (fun _ => _) draw ())
        pState d ok
      simp only [coreRun, Functor.map_map] at ih
      have h := congrArg (Functor.map (fun r : _ × _ =>
        ((⟨ch, r.1⟩ : Generic.Transcript plainRoles (ProtocolSpec.challenge C _)), r.2))) ih
      simp only [Functor.map_map] at h ⊢
      exact h
  | _, _, _, _, _, _, _, .proverUpdate step k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_proverUpdate, _root_.map_bind]
      refine bind_congr fun p' => ?_
      exact map_drawnRunAux k draw p' d ok
  | _, _, _, _, _, _, _, .verifierRun prog k, draw, pState, d, ok => by
      simp only [coreRun, drawnRunAux_verifierRun]
      have h₁ := map_drawnRunAux (k (prog.eval d).2) draw pState d
        (ok && (prog.eval d).1.all VerifierCheck.holds)
      have h₂ := map_drawnRunAux (k (prog.eval d).2) draw pState d
        (true && (prog.eval d).1.all VerifierCheck.holds)
      simp only [coreRun, Functor.map_map] at h₁ h₂ ⊢
      have h₃ := congrArg (Functor.map (fun r : _ × _ × _ => (r.1, r.2.2))) h₂
      simp only [Functor.map_map] at h₃
      rw [h₁]
      have h₄ := congrArg (Functor.map (fun r : _ × _ =>
        (r.1, (k (prog.eval d).2).evalClaim d r.1, r.2))) h₃
      simp only [Functor.map_map] at h₄
      exact h₄.symm

variable {m : Mode} {c : OracleScope} {Mid Out : OracleBundle} {P Q R StmtMid StmtOut : Type}

/-- The transcript and the final state of a drawn run do not depend on the running verdict. -/
theorem map_drawnRunAux_core {p : m.Tree} (s : Choreo m c Out P Q StmtOut p)
    (draw : ModeDraw m p) (pState : P) (d : c.bundle.Data) (ok : Bool) :
    (fun o => (o.1, o.2.1.2)) <$> drawnRunAux s draw pState d ok = coreRun s draw pState d := by
  have h := congrArg (Functor.map (fun r : _ × _ × _ => (r.1, r.2.2)))
    (map_drawnRunAux s draw pState d ok)
  simpa only [Functor.map_map, id_map'] using h

/-- **The core run of a composition.** It runs `s₁` with the draws of the prefix, then `s₂` on the
path of `s₁`'s transcript from the claim that `eval` reads from that transcript and from the final
state of `s₁`. -/
theorem coreRun_bindPath {p₁ : m.Tree} {p₂ : Path p₁ → m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path))
    (draw : ModeDraw m (FreeM.append p₁ p₂)) (pState : P) (d : c.bundle.Data) :
    coreRun (s₁.bindPath s₂) draw pState d = (do
      let r₁ ← coreRun s₁ (prefixDraw m.roles p₁ p₂ draw) pState d
      let r₂ ← coreRun (s₂ r₁.1.path (s₁.evalClaim d r₁.1).1)
        (suffixDraw m.roles p₁ p₂ draw r₁.1.path) r₁.2 (s₁.evalClaim d r₁.1).2
      pure (Generic.Transcript.append p₁ p₂ r₁.1 r₂.1, r₂.2)) := by
  have h₁ := map_drawnRunAux s₁ (prefixDraw m.roles p₁ p₂ draw) pState d true
  rw [coreRun, drawnRunAux_bindPath]
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  have h₂ : ∀ o₁ : Outcome m.roles p₁ (fun _ => (StmtMid × Mid.Data) × Q) (StmtMid × Mid.Data),
      (do
        let o₂ ← drawnRunAux (s₂ o₁.1.path o₁.2.1.1.1)
          (suffixDraw m.roles p₁ p₂ draw o₁.1.path) o₁.2.1.2 o₁.2.1.1.2 o₁.2.2.isSome
        pure (Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2.1.2)) =
      (fun r : (Generic.Transcript m.roles p₁ × ((StmtMid × Mid.Data) × Q)) => do
        let r₂ ← coreRun (s₂ r.1.path r.2.1.1) (suffixDraw m.roles p₁ p₂ draw r.1.path) r.2.2
          r.2.1.2
        pure (Generic.Transcript.append p₁ p₂ r.1 r₂.1, r₂.2)) (o₁.1, o₁.2.1) := by
    intro o₁
    simp only [← map_drawnRunAux_core _ _ _ _ o₁.2.2.isSome, bind_map_left]
  simp only [h₂]
  let G : (Generic.Transcript m.roles p₁ × ((StmtMid × Mid.Data) × Q)) →
      ProbComp (Generic.Transcript m.roles (FreeM.append p₁ p₂) × R) := fun r => do
    let r₂ ← coreRun (s₂ r.1.path r.2.1.1) (suffixDraw m.roles p₁ p₂ draw r.1.path) r.2.2 r.2.1.2
    pure (Generic.Transcript.append p₁ p₂ r.1 r₂.1, r₂.2)
  have h₃ := congrArg (fun z => z >>= G) h₁
  simpa only [bind_map_left, G] using h₃

section Uniform

variable {In Mid Out : OracleBundle} {X X₂ X₃ P Q R : Type} {p p₁ p₂ : OracleProtocolSpec}

/-- The uniform draws below a public message are the uniform draws of the continuation. -/
@[simp] theorem childDraw_uniformDraw_message {X : Type} (rest : X → OracleProtocolSpec)
    [∀ x, HasUniformChallenges (rest x)] (x : X) :
    childDraw oracleRoles (.message X) rest (uniformDraw (OracleProtocolSpec.message X rest)) x =
      uniformDraw (rest x) :=
  rfl

/-- The uniform draws below an oracle message are the uniform draws of the continuation. -/
@[simp] theorem childDraw_uniformDraw_oracle {X : Type} (I : OracleInterface X)
    (rest : OracleProtocolSpec) [HasUniformChallenges rest] :
    childDraw oracleRoles (.oracle X I) (fun _ => rest)
      (uniformDraw (OracleProtocolSpec.oracle X I rest)) () = uniformDraw rest :=
  rfl

/-- The uniform draws below a challenge are the uniform draws of the continuation. -/
@[simp] theorem childDraw_uniformDraw_challenge {X : Type} [SampleableType X]
    (rest : OracleProtocolSpec) [HasUniformChallenges rest] :
    childDraw oracleRoles (.challenge X) (fun _ => rest)
      (uniformDraw (OracleProtocolSpec.challenge X rest)) () = uniformDraw rest :=
  rfl

/-- The uniform draw at a root challenge is the uniform sampler of its type. -/
@[simp] theorem rootDraw_uniformDraw_challenge {X : Type} [SampleableType X]
    (rest : OracleProtocolSpec) [HasUniformChallenges rest] (h) :
    rootDraw oracleRoles (.challenge X) (fun _ => rest)
      (uniformDraw (OracleProtocolSpec.challenge X rest)) h = ($ᵗ X) :=
  rfl

/-- The honest run of a script with uniform challenges: the transcript and the prover's final
state. -/
def scriptRun [HasUniformChallenges p] (s : X → Choreo .oracle (.base In) Out P Q X₂ p)
    (x : X) (d : In.Data) (w : P) : ProbComp (OracleTranscript p × Q) :=
  coreRun (s x) (uniformDraw p) w d

/-- **The honest run of a composition** with uniform challenges: the honest run of the first
script, then that of the second from the claim of the first transcript. -/
theorem scriptRun_bind [HasUniformChallenges p₁] [HasUniformChallenges p₂]
    (s₁ : X → Choreo .oracle (.base In) Mid P Q X₂ p₁)
    (s₂ : X₂ → Choreo .oracle (.base Mid) Out Q R X₃ p₂) (x : X) (d : In.Data) (w : P) :
    scriptRun (fun x => (s₁ x).bind s₂) x d w = (do
      let r₁ ← scriptRun s₁ x d w
      let r₂ ← scriptRun s₂ ((s₁ x).evalClaim d r₁.1).1 ((s₁ x).evalClaim d r₁.1).2 r₁.2
      pure (Generic.Transcript.append p₁ (fun _ => p₂) r₁.1 r₂.1, r₂.2)) := by
  unfold scriptRun Choreo.bind
  rw [coreRun_bindPath, uniformDraw_append]
  simp only [prefixDraw_combineDraw, suffixDraw_combineDraw]

end Uniform

end Interactive.Choreo
