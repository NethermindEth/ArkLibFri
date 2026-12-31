/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.Interactive.Choreo.Repeat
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
* `Choreo.roundsRun`, `Choreo.repeatJoin`: the core runs of the rounds of a loop, and the
  transcript of a loop from those of its rounds and of its tail.

## Main statements

* `Choreo.map_drawnRunAux`: the transcript and the prover's output of a drawn run do not depend on
  the running verdict, and the output claim is `Choreo.evalClaim` of the transcript.
* `Choreo.coreRun_bindPath`, `Choreo.scriptRun_bind`: the core run of a composition.
* `Choreo.coreRun_repeatUp`, `Choreo.scriptRun_repeatUp`: the core run of a loop.
* `Choreo.repeatSplit_repeatJoin`, `Choreo.repeatJoin_repeatSplit`: splitting the transcript of a
  loop inverts `repeatJoin`.
* `Choreo.evalClaim_bind`, `Choreo.evalClaim_repeatUp`: the claim of a composition and of a loop
  on a joined transcript.
* `Choreo.roundsRun_eq_map_roundsClaim`: the rounds of a loop return the claim of their
  transcripts.
* `Choreo.scriptRun_done_bind`: the honest run of a composition whose first script makes no
  move.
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

section Loop

variable {m : Mode} {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}
  {Out : OracleBundle} {R StmtOut : Type}

/-- The core runs of the first `n` rounds of a loop, one after the other: the transcripts of the
rounds, then the statement, the oracle data and the prover's state after them. -/
def roundsRun : (n : ℕ) →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (draws : (i : Fin n) → ModeDraw m (p i)) → T 0 → (B 0).Data → W 0 →
    ProbComp (((i : Fin n) → Generic.Transcript m.roles (p i)) × T n × (B n).Data × W n)
  | 0, _, _, x, d, w => pure (fun i => i.elim0, x, d, w)
  | n + 1, body, draws, x, d, w => do
      let s ← roundsRun n (fun i => body i.castSucc) (fun i => draws i.castSucc) x d w
      let r ← coreRun (body (Fin.last n) s.2.1) (draws (Fin.last n)) s.2.2.2 s.2.2.1
      pure (Fin.snoc (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) s.1 r.1,
        ((body (Fin.last n) s.2.1).evalClaim s.2.2.1 r.1).1,
        ((body (Fin.last n) s.2.1).evalClaim s.2.2.1 r.1).2, r.2)

/-- The transcript of a loop from the transcripts of its rounds and of its tail. -/
def repeatJoin : (n : ℕ) → {q : m.Tree} →
    ((i : Fin n) → Generic.Transcript m.roles (p i)) → Generic.Transcript m.roles q →
    Generic.Transcript m.roles (repeatProtocolSpec p n q)
  | 0, _, _, trq => trq
  | n + 1, q, trs, trq =>
      repeatJoin n (fun i => trs i.castSucc)
        (Generic.Transcript.append (p n) (fun _ => q) (trs (Fin.last n)) trq)

/-- **The core run of a loop**: the core runs of the rounds, then that of the tail from the
statement, the oracle data and the prover's state after the rounds. -/
theorem coreRun_repeatUp : (n : ℕ) → {q : m.Tree} →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q) →
    (draws : (i : Fin n) → ModeDraw m (p i)) → (drawq : ModeDraw m q) →
    (x : T 0) → (d : (B 0).Data) → (w : W 0) →
    coreRun (repeatUp n body tail x) (repeatNodes (M := ProbComp) n q draws drawq) w d = (do
      let s ← roundsRun n body draws x d w
      let r ← coreRun (tail s.2.1) drawq s.2.2.2 s.2.2.1
      pure (repeatJoin n s.1 r.1, r.2))
  | 0, _, body, tail, draws, drawq, x, d, w => by
      simp [repeatUp, repeatNodes, roundsRun, repeatJoin]
  | n + 1, q, body, tail, draws, drawq, x, d, w => by
      have ih := coreRun_repeatUp n (fun i => body i.castSucc)
        (fun y => (body (Fin.last n) y).bind tail) (fun i => draws i.castSucc)
        (combineDraw m.roles (p n) (fun _ => q) (draws (Fin.last n)) fun _ => drawq) x d w
      simp only [repeatUp, repeatNodes, roundsRun, repeatJoin]
      refine ih.trans ?_
      have hp : prefixDraw m.roles (p (Fin.last n)) (fun _ => q)
          (combineDraw m.roles (p n) (fun _ => q) (draws (Fin.last n)) fun _ => drawq) =
          draws (Fin.last n) :=
        prefixDraw_combineDraw m.roles (p n) (fun _ => q) (draws (Fin.last n)) fun _ => drawq
      have hs : suffixDraw m.roles (p (Fin.last n)) (fun _ => q)
          (combineDraw m.roles (p n) (fun _ => q) (draws (Fin.last n)) fun _ => drawq) =
          fun _ => drawq :=
        suffixDraw_combineDraw m.roles (p n) (fun _ => q) (draws (Fin.last n)) fun _ => drawq
      simp only [Choreo.bind, coreRun_bindPath, bind_assoc, LawfulMonad.pure_bind, hp, hs,
        Fin.snoc_castSucc, Fin.snoc_last]
      rfl

/-- **The honest run of a loop** with uniform challenges: the rounds, then the tail. -/
theorem scriptRun_repeatUp {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type}
    {p : ℕ → OracleProtocolSpec} {Out : OracleBundle} {R StmtOut : Type} (n : ℕ)
    {q : OracleProtocolSpec} [∀ i : Fin n, HasUniformChallenges (p i)] [HasUniformChallenges q]
    (body : (i : Fin n) → T i →
      Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (tail : T n → Choreo .oracle (.base (B n)) Out (W n) R StmtOut q)
    (x : T 0) (d : (B 0).Data) (w : W 0) :
    scriptRun (repeatUp n body tail) x d w = (do
      let s ← roundsRun n body (fun i => uniformDraw (p i)) x d w
      let r ← scriptRun tail s.2.1 s.2.2.1 s.2.2.2
      pure (repeatJoin n s.1 r.1, r.2)) := by
  unfold scriptRun
  rw [uniformDraw_repeatProtocolSpec]
  exact coreRun_repeatUp n body tail _ _ x d w

end Loop

section Split

variable {m : Mode} {p : ℕ → m.Tree}

/-- The transcripts of the rounds and of the tail of a loop. -/
def repeatSplit : (n : ℕ) → {q : m.Tree} → Generic.Transcript m.roles (repeatProtocolSpec p n q) →
    ((i : Fin n) → Generic.Transcript m.roles (p i)) × Generic.Transcript m.roles q
  | 0, _, tr => (fun i => i.elim0, tr)
  | n + 1, q, tr =>
      let s := repeatSplit n (q := FreeM.append (p n) fun _ => q) tr
      let t := Generic.Transcript.split (p n) (fun _ => q) s.2
      (Fin.snoc (α := fun i : Fin (n + 1) => Generic.Transcript m.roles (p i)) s.1 t.1, t.2)

/-- Splitting the transcript of a loop gives back the transcripts of its rounds and of its
tail. -/
theorem repeatSplit_repeatJoin : (n : ℕ) → {q : m.Tree} →
    (trs : (i : Fin n) → Generic.Transcript m.roles (p i)) → (trq : Generic.Transcript m.roles q) →
    repeatSplit n (repeatJoin n trs trq) = (trs, trq)
  | 0, _, trs, trq => by
      simp only [repeatSplit, repeatJoin]
      exact Prod.ext (funext fun i => i.elim0) rfl
  | n + 1, q, trs, trq => by
      simp only [repeatSplit, repeatJoin]
      rw [repeatSplit_repeatJoin n]
      simp only [Generic.Transcript.split_append]
      exact Prod.ext (Fin.snoc_init_self trs) rfl

/-- Joining the transcripts of the rounds and of the tail of a loop gives the transcript back. -/
theorem repeatJoin_repeatSplit : (n : ℕ) → {q : m.Tree} →
    (tr : Generic.Transcript m.roles (repeatProtocolSpec p n q)) →
    repeatJoin n (repeatSplit n tr).1 (repeatSplit n tr).2 = tr
  | 0, _, _ => rfl
  | n + 1, q, tr => by
      simp only [repeatSplit, repeatJoin, Fin.snoc_castSucc, Fin.snoc_last,
        Generic.Transcript.append_split]
      exact repeatJoin_repeatSplit n tr

end Split

section Claim

variable {m : Mode} {c : OracleScope} {Mid Out : OracleBundle} {P Q R StmtMid StmtOut : Type}

/-- The claim of a composition on a joined transcript is the claim of the second script, from the
claim of the first. -/
theorem evalClaim_bind {p₁ p₂ : m.Tree} (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂) (d : c.bundle.Data)
    (tr₁ : Generic.Transcript m.roles p₁) (tr₂ : Generic.Transcript m.roles p₂) :
    (s₁.bind s₂).evalClaim d (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) =
      (s₂ (s₁.evalClaim d tr₁).1).evalClaim (s₁.evalClaim d tr₁).2 tr₂ := by
  simp only [evalClaim, eval_bind]

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → m.Tree}

/-- The claim after the first `n` rounds of a loop, from the transcripts of the rounds. -/
def roundsClaim : (n : ℕ) →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    T 0 → (B 0).Data → ((i : Fin n) → Generic.Transcript m.roles (p i)) → T n × (B n).Data
  | 0, _, x, d, _ => (x, d)
  | n + 1, body, x, d, trs =>
      let cl := roundsClaim n (fun i => body i.castSucc) x d (fun i => trs i.castSucc)
      (body (Fin.last n) cl.1).evalClaim cl.2 (trs (Fin.last n))

/-- The claim of a loop on the transcript joined from those of its rounds and of its tail. -/
theorem evalClaim_repeatUp : (n : ℕ) → {q : m.Tree} →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (tail : T n → Choreo m (.base (B n)) Out (W n) R StmtOut q) → (x : T 0) → (d : (B 0).Data) →
    (trs : (i : Fin n) → Generic.Transcript m.roles (p i)) →
    (trq : Generic.Transcript m.roles q) →
    (repeatUp n body tail x).evalClaim d (repeatJoin n trs trq) =
      (tail (roundsClaim n body x d trs).1).evalClaim (roundsClaim n body x d trs).2 trq
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, q, body, tail, x, d, trs, trq => by
      have ih := evalClaim_repeatUp n (fun i => body i.castSucc)
        (fun y => (body (Fin.last n) y).bind tail) x d (fun i => trs i.castSucc)
        (Generic.Transcript.append (p n) (fun _ => q) (trs (Fin.last n)) trq)
      simp only [repeatUp, repeatJoin, roundsClaim]
      refine ih.trans ?_
      exact evalClaim_bind _ _ _ _ _

/-- The statement and the oracle data after the rounds of a loop are the claim of the transcripts
of the rounds. -/
theorem roundsRun_eq_map_roundsClaim : (n : ℕ) →
    (body : (i : Fin n) → T i →
      Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i)) →
    (draws : (i : Fin n) → ModeDraw m (p i)) → (x : T 0) → (d : (B 0).Data) → (w : W 0) →
    roundsRun n body draws x d w =
      (fun s ↦ (s.1, (roundsClaim n body x d s.1).1, (roundsClaim n body x d s.1).2, s.2.2.2)) <$>
        roundsRun n body draws x d w
  | 0, _, _, _, _, _ => by simp [roundsRun, roundsClaim]
  | n + 1, body, draws, x, d, w => by
      have ih := roundsRun_eq_map_roundsClaim n (fun i ↦ body i.castSucc)
        (fun i ↦ draws i.castSucc) x d w
      simp only [roundsRun]
      rw [ih]
      simp only [bind_map_left, roundsClaim, _root_.map_bind, LawfulApplicative.map_pure,
        Fin.snoc_castSucc, Fin.snoc_last]

end Claim

/-- **The honest run of a composition whose first script makes no move**: the first script only
changes the claim and the prover's state. -/
theorem scriptRun_done_bind {In Mid Out : OracleBundle}
    {X X₂ X₃ P Q R' : Type} {p₂ : OracleProtocolSpec} [HasUniformChallenges p₂]
    (s₁ : X → Choreo .oracle (.base In) Mid P Q X₂ OracleProtocolSpec.done)
    (s₂ : X₂ → Choreo .oracle (.base Mid) Out Q R' X₃ p₂) (x : X) (d : In.Data) (w : P) :
    scriptRun (p := p₂) (fun x => (s₁ x).bind s₂) x d w = (do
      let r₁ ← scriptRun s₁ x d w
      scriptRun s₂ ((s₁ x).evalClaim d r₁.1).1 ((s₁ x).evalClaim d r₁.1).2 r₁.2) := by
  unfold scriptRun
  refine (coreRun_bindPath _ _ _ _ _).trans ?_
  have h_pre : prefixDraw oracleRoles OracleProtocolSpec.done (fun _ => p₂) (uniformDraw p₂) =
      uniformDraw OracleProtocolSpec.done :=
    funext fun c => c.val.elim
  rw [h_pre]
  refine bind_congr fun r₁ => ?_
  exact _root_.bind_pure _

end Interactive.Choreo
