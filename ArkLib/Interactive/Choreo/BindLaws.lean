/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness

/-!
# Monad laws of `Choreo.bind` on the denotations

This module proves the monad laws of `Choreo.bind` on three meanings of a script. The three
meanings are its evaluation (`Choreo.eval`), its oracle verifier, and its joint run
(`Choreo.jointRunAux`). The laws of the joint run are also stated for its possible outcomes. The
unit is `Choreo.done x (OracleMap.id _)`, which outputs `x` and keeps the oracles.

The protocol indices of the two sides are generally not definitionally equal.
`s.bind fun y => done y _` runs on `FreeM.append p fun _ => .pure ()`. The two bracketings of a
triple composition run on the two bracketings of `FreeM.append`. The trees are propositionally
equal (`FreeM.append_assoc` and the right unit of free-monad bind), but a statement across that
equality would need a cast. Each law is therefore stated through a transcript correspondence, on
transcripts built with `Generic.Transcript.append`. Every transcript of an appended protocol has
this form (`Generic.Transcript.append_split`). No statement contains a cast. The left unit needs
no transcript conversion: `FreeM.append (.pure ()) fun _ => p` is `p` by definition.

## Main statements

* `Choreo.mem_support_jointRunAux_bindPath_iff`: the possible outcomes of the joint run of
  `s₁.bindPath s₂`, exactly, in both directions and with transcripts.
  `Choreo.append_mem_support_jointRunAux_bindPath_iff` and its `bind` form state it on an appended
  transcript.
* `Choreo.eq_of_mem_support_jointRunAux`: an accepted joint run outputs the prover's claim.
* Left unit: `Choreo.eval_done_bind`, `Choreo.jointRunAux_done_bind` (an equality of joint runs,
  stronger than equality of supports) and `Choreo.oracleVerifier_done_bind_agrees`.
* Right unit: `Choreo.eval_bind_done`, `Choreo.jointRunAux_bind_done` (an equality of programs),
  `Choreo.append_mem_support_jointRunAux_bind_done_iff` and
  `Choreo.oracleVerifier_bind_done_decisionOn`.
* Associativity: `Choreo.eval_bind_assoc`, `Choreo.withDraw_bind_assoc` (an equality of joint runs
  under any challenge samplers), `Choreo.append_mem_support_jointRunAux_bind_assoc_iff` and
  `Choreo.oracleVerifier_bind_assoc_decisionOn`.

## Implementation notes

The support characterization, the right unit and associativity of the joint run follow from
`Choreo.jointRunAux_bindPath`, the law for the joint run of a composition in `Completeness.lean`.
The right unit needs `Choreo.eq_of_mem_support_jointRunAux`: the unit recomputes the verdict as
`if ok then some claim else none`, which equals the verdict of the inner run only on its possible
outcomes.

The right-unit and associativity laws for the oracle verifier are stated with `decisionOn` on
appended transcripts. An `OracleVerifier.Agrees` form needs the two verifiers on one protocol
index, and the two indices are not definitionally equal.

The two sides of associativity query the challenges of different protocols, so their joint runs are
not programs over the same oracles. `Choreo.withDraw_bind_assoc` samples the challenges of the
three parts, and compares the two distributions through `Choreo.reassoc`, which moves the brackets
of a transcript.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM OracleComp

/-! ### The verdict of a joint run -/

/-- **An accepted joint run outputs the prover's claim.** On every possible outcome of a joint
run, an accepted verdict is the output statement and output oracle data that the prover
returns. -/
theorem eq_of_mem_support_jointRunAux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {P : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    ∀ obs ∈ support (s.jointRunAux pState d ok), ∀ r, obs.2.2 = some r → r = obs.2.1.1
  | _, _, _, _, .finish oo dec, q, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_pure_iff] at hobs
      subst hobs
      dsimp only at hr ⊢
      split at hr
      · exact (Option.some.inj hr).symm
      · exact absurd hr (by simp)
  | .plain, _, _, _, .send X msg k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := hobs
      exact eq_of_mem_support_jointRunAux (k x) p' d ok res hres r hr
  | .oracle, _, _, _, .send X msg k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalMessage, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := hobs
      exact eq_of_mem_support_jointRunAux (k x) p' d ok res hres r hr
  | .oracle, c, _, _, .sendOracle X I msg k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif,
        support_simulateQ_liftChalOracle, mem_support_pure_iff] at hobs
      obtain ⟨⟨x, p'⟩, -, res, hres, rfl⟩ := hobs
      exact eq_of_mem_support_jointRunAux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p'
        (d, x) ok res hres r hr
  | .plain, _, _, _, .challenge C k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      exact eq_of_mem_support_jointRunAux (k ch) pState d ok res hres r hr
  | .oracle, _, _, _, .challenge C k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_drawRootChal,
        support_simulateQ_liftChalChallenge, mem_support_pure_iff] at hobs
      obtain ⟨ch, -, res, hres, rfl⟩ := hobs
      exact eq_of_mem_support_jointRunAux (k ch) pState d ok res hres r hr
  | _, _, _, _, .proverUpdate step k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux, mem_support_bind_iff, support_liftUnif] at hobs
      obtain ⟨p', -, hobs⟩ := hobs
      exact eq_of_mem_support_jointRunAux k p' d ok obs hobs r hr
  | _, _, _, _, .verifierRun prog k, pState, d, ok, obs, hobs, r, hr => by
      simp only [jointRunAux] at hobs
      exact eq_of_mem_support_jointRunAux _ pState d _ obs hobs r hr

/-- On every possible outcome of a joint run, the verdict is the prover's claim when it is
present, and `none` otherwise. -/
theorem verdict_eq_of_mem_support_jointRunAux {Out : OracleBundle} {Q StmtOut : Type}
    {m : Mode} {c : OracleScope} {P : Type} {p : m.Tree}
    (s : Choreo m c Out P Q StmtOut p) (pState : P) (d : c.bundle.Data) (ok : Bool)
    (obs : Outcome m.roles p (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data))
    (h : obs ∈ support (s.jointRunAux pState d ok)) :
    obs.2.2 = if obs.2.2.isSome then some obs.2.1.1 else none := by
  rcases hv : obs.2.2 with _ | r
  · rfl
  · rw [eq_of_mem_support_jointRunAux s pState d ok obs h r hv]
    rfl

/-! ### The possible outcomes of a composition -/

/-- **The possible outcomes of `bindPath`, exactly.** An outcome is possible for the joint run of
`s₁.bindPath s₂` exactly when it combines possible outcomes `o₁` of `s₁` and `o₂` of `s₂` as
follows. Its transcript is the append of the transcripts of `o₁` and `o₂`, and its prover output
and verdict are those of `o₂`. The run of `s₂` starts on the path of `o₁`'s transcript, from the
output statement, output oracle data and final state of `o₁`. Its running verdict is whether `o₁`
accepted. `Choreo.support_jointRunAux_bindPath` is the forward direction without the
transcript. -/
theorem mem_support_jointRunAux_bindPath_iff : {m : Mode} → {c : OracleScope} →
    {Mid Out : OracleBundle} → {P Q R StmtMid StmtOut : Type} → {p₁ : m.Tree} →
    {p₂ : Path p₁ → m.Tree} →
    (s₁ : Choreo m c Mid P Q StmtMid p₁) →
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path)) →
    (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    (obs : Outcome m.roles (FreeM.append p₁ p₂) (fun _ => (StmtOut × Out.Data) × R)
      (StmtOut × Out.Data)) →
    obs ∈ support ((s₁.bindPath s₂).jointRunAux pState d ok) ↔
      ∃ o₁ ∈ support (s₁.jointRunAux pState d ok),
        ∃ o₂ ∈ support ((s₂ o₁.1.path o₁.2.1.1.1).jointRunAux o₁.2.1.2 o₁.2.1.1.2
            o₁.2.2.isSome),
          obs = ⟨Generic.Transcript.append p₁ p₂ o₁.1 o₂.1, o₂.2⟩ := by
  intro m c Mid Out P Q R StmtMid StmtOut p₁ p₂ s₁ s₂ pState d ok obs
  simp only [jointRunAux_bindPath, mem_support_bind_iff, support_simulateQ_liftFst,
    support_simulateQ_liftSnd, mem_support_pure_iff]

/-- **The possible outcomes of `bindPath`, on an appended transcript.** Consider an outcome whose
transcript is `Generic.Transcript.append p₁ p₂ tr₁ tr₂`. It is possible for the joint run of
`s₁.bindPath s₂` exactly when two conditions hold for some outcome `o₁` with transcript `tr₁`.
The outcome `o₁` is possible for `s₁`. The outcome with transcript `tr₂` and the same prover output
and verdict is possible for the run of `s₂` that starts from `o₁`. Every transcript of the
composed protocol is such an append (`Generic.Transcript.append_split`). -/
theorem append_mem_support_jointRunAux_bindPath_iff {m : Mode} {c : OracleScope}
    {Mid Out : OracleBundle} {P Q R StmtMid StmtOut : Type} {p₁ : m.Tree}
    {p₂ : Path p₁ → m.Tree} (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo m (.base Mid) Out Q R StmtOut (p₂ path))
    (pState : P) (d : c.bundle.Data) (ok : Bool) (tr₁ : Generic.Transcript m.roles p₁)
    (tr₂ : Generic.Transcript m.roles (p₂ tr₁.path))
    (o : ((StmtOut × Out.Data) × R) × Option (StmtOut × Out.Data)) :
    ⟨Generic.Transcript.append p₁ p₂ tr₁ tr₂, o⟩ ∈
        support ((s₁.bindPath s₂).jointRunAux pState d ok) ↔
      ∃ o₁ : ((StmtMid × Mid.Data) × Q) × Option (StmtMid × Mid.Data),
        ⟨tr₁, o₁⟩ ∈ support (s₁.jointRunAux pState d ok) ∧
        ⟨tr₂, o⟩ ∈ support ((s₂ tr₁.path o₁.1.1.1).jointRunAux o₁.1.2 o₁.1.1.2 o₁.2.isSome) := by
  rw [mem_support_jointRunAux_bindPath_iff]
  constructor
  · rintro ⟨⟨t₁, o₁⟩, h₁, ⟨t₂, o₂⟩, h₂, he⟩
    have hs := congrArg (Generic.Transcript.split p₁ p₂) (congrArg Sigma.fst he)
    simp only [Generic.Transcript.split_append] at hs
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp hs
    cases h
    obtain ⟨-, h⟩ := Sigma.mk.inj_iff.mp he
    cases h
    exact ⟨o₁, h₁, h₂⟩
  · rintro ⟨o₁, h₁, h₂⟩
    exact ⟨⟨tr₁, o₁⟩, h₁, ⟨tr₂, o⟩, h₂, rfl⟩

/-- `append_mem_support_jointRunAux_bindPath_iff` for `bind`, where the second script does not
depend on the path of the first. -/
theorem append_mem_support_jointRunAux_bind_iff {m : Mode} {c : OracleScope}
    {Mid Out : OracleBundle} {P Q R StmtMid StmtOut : Type} {p₁ p₂ : m.Tree}
    (s₁ : Choreo m c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂)
    (pState : P) (d : c.bundle.Data) (ok : Bool) (tr₁ : Generic.Transcript m.roles p₁)
    (tr₂ : Generic.Transcript m.roles p₂)
    (o : ((StmtOut × Out.Data) × R) × Option (StmtOut × Out.Data)) :
    ⟨Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂, o⟩ ∈
        support ((s₁.bind s₂).jointRunAux pState d ok) ↔
      ∃ o₁ : ((StmtMid × Mid.Data) × Q) × Option (StmtMid × Mid.Data),
        ⟨tr₁, o₁⟩ ∈ support (s₁.jointRunAux pState d ok) ∧
        ⟨tr₂, o⟩ ∈ support ((s₂ o₁.1.1.1).jointRunAux o₁.1.2 o₁.1.1.2 o₁.2.isSome) :=
  append_mem_support_jointRunAux_bindPath_iff s₁ (fun _ => s₂) pState d ok tr₁ tr₂ o

/-! ### Left unit -/

section leftUnit

variable {m : Mode} {In Out : OracleBundle} {Q R StmtMid StmtOut : Type} {p : m.Tree}

/-- **Left unit, evaluation.** Running `done x` (the identity on the oracles) and then `s` evaluates
as `s x`. The protocol `FreeM.append (pure ()) fun _ => p` of the composition is `p` by
definition. -/
@[simp]
theorem eval_done_bind (x : StmtMid) (s : StmtMid → Choreo m (.base In) Out Q R StmtOut p)
    (d : In.Data) (tr : Generic.Transcript m.roles p) :
    ((done (m := m) (c := .base In) (Q := Q) x (OracleMap.id In)).bind s).eval d tr =
      (s x).eval d tr := by
  simp only [bind, bindPath, eval, VerifierComp.eval_pure, eval_mapBundle, List.nil_append]
  rfl

/-- **Left unit, joint run.** The joint run of `done x` followed by `s` is the joint run of
`s x`. -/
@[simp]
theorem jointRunAux_done_bind (x : StmtMid) (s : StmtMid → Choreo m (.base In) Out Q R StmtOut p)
    (q : Q) (d : In.Data) (ok : Bool) :
    ((done (m := m) (c := .base In) (Q := Q) x (OracleMap.id In)).bind s).jointRunAux q d ok =
      (s x).jointRunAux q d ok := by
  simp only [bind, bindPath, jointRunAux_verifierRun, jointRunAux_mapBundle,
    VerifierComp.eval_pure, List.all_nil, Bool.and_true]
  rfl

/-- **Left unit, oracle verifier.** The oracle verifier of `done x` followed by `s` agrees with the
oracle verifier of `s`. -/
theorem oracleVerifier_done_bind_agrees {p : OracleProtocolSpec}
    (s : StmtMid → Choreo .oracle (.base In) Out Q R StmtOut p) :
    (oracleVerifier fun x => (done (c := .base In) (Q := Q) x (OracleMap.id In)).bind s).Agrees
      (oracleVerifier s) := by
  refine OracleVerifier.Agrees.of_verifyWith (fun x d tr => ?_) (fun x d tr _ _ => ?_)
  · refine (oracleVerifier_verifyWith_eq _ x d tr).1.trans
      (Eq.trans ?_ (oracleVerifier_verifyWith_eq s x d tr).1.symm)
    rw [eval_done_bind]
  · refine (oracleVerifier_verifyWith_eq _ x d tr).2.trans
      (Eq.trans ?_ (oracleVerifier_verifyWith_eq s x d tr).2.symm)
    rw [eval_done_bind]

end leftUnit

/-! ### Right unit -/

section rightUnit

variable {m : Mode} {c : OracleScope} {Mid : OracleBundle} {P Q StmtMid : Type} {p : m.Tree}

/-- **Right unit, evaluation.** Running `s` and then `done y` (the identity on the oracles)
evaluates, on the transcript of `s` followed by the empty transcript, as `s`. -/
@[simp]
theorem eval_bind_done (s : Choreo m c Mid P Q StmtMid p) (d : c.bundle.Data)
    (tr : Generic.Transcript m.roles p) :
    (s.bind fun y => done y (OracleMap.id Mid)).eval d
        (Generic.Transcript.append p _ tr ⟨⟩) = s.eval d tr := by
  rw [eval_bind]
  simp only [eval, VerifierComp.eval_pure, List.append_nil]
  rfl

/-- **Right unit, possible outcomes.** Consider an outcome whose transcript is a transcript of `s`
followed by the empty transcript. It is possible for the joint run of `s` followed by `done y`
exactly when the same outcome without the empty suffix is possible for `s`. -/
theorem append_mem_support_jointRunAux_bind_done_iff (s : Choreo m c Mid P Q StmtMid p)
    (pState : P) (d : c.bundle.Data) (ok : Bool) (tr : Generic.Transcript m.roles p)
    (o : ((StmtMid × Mid.Data) × Q) × Option (StmtMid × Mid.Data)) :
    ⟨Generic.Transcript.append p _ tr ⟨⟩, o⟩ ∈
        support ((s.bind fun y => done y (OracleMap.id Mid)).jointRunAux pState d ok) ↔
      ⟨tr, o⟩ ∈ support (s.jointRunAux pState d ok) := by
  rw [append_mem_support_jointRunAux_bind_iff]
  simp only [jointRunAux, VerifierComp.eval_pure, List.all_nil, Bool.and_true,
    mem_support_pure_iff, Sigma.mk.inj_iff, heq_iff_eq, true_and]
  constructor
  · rintro ⟨⟨⟨⟨t, dd⟩, q⟩, v⟩, h₁, rfl⟩
    have hv := verdict_eq_of_mem_support_jointRunAux s pState d ok _ h₁
    dsimp only at hv
    rw [show (OracleMap.id Mid).f dd = dd from rfl, ← hv]
    exact h₁
  · intro h
    obtain ⟨⟨⟨t, dd⟩, q⟩, v⟩ := o
    refine ⟨_, h, ?_⟩
    have hv := verdict_eq_of_mem_support_jointRunAux s pState d ok _ h
    dsimp only at hv
    rw [show (OracleMap.id Mid).f dd = dd from rfl, ← hv]

/-- **Right unit, joint run.** The joint run of `s` followed by `done y` is the joint run of `s`,
with the empty transcript appended. `liftFst` sends the challenge queries of `s` to the composed
protocol. This is an equality of programs. -/
theorem jointRunAux_bind_done (s : Choreo m c Mid P Q StmtMid p) (pState : P)
    (d : c.bundle.Data) (ok : Bool) :
    (s.bind fun y => done y (OracleMap.id Mid)).jointRunAux pState d ok =
      (fun o => ⟨Generic.Transcript.append p (fun _ => (.pure ⟨⟩ : m.Tree)) o.1 ⟨⟩, o.2⟩) <$>
        simulateQ (liftFst m.roles p fun _ => (.pure ⟨⟩ : m.Tree)) (s.jointRunAux pState d ok) := by
  rw [bind, jointRunAux_bindPath, map_eq_bind_pure_comp]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  rw [support_simulateQ_liftFst] at ho
  simp only [jointRunAux, VerifierComp.eval_pure, List.all_nil, Bool.and_true, simulateQ_pure,
    LawfulMonad.pure_bind, Function.comp_apply]
  rw [show (OracleMap.id Mid).f o.2.1.1.2 = o.2.1.1.2 from rfl]
  have hv := verdict_eq_of_mem_support_jointRunAux s pState d ok o ho
  exact congrArg (fun v => pure
    (⟨Generic.Transcript.append p (fun _ => (.pure ⟨⟩ : m.Tree)) o.1 ⟨⟩, o.2.1, v⟩ : Outcome
      m.roles _ (fun _ => (StmtMid × Mid.Data) × Q) (StmtMid × Mid.Data))) hv.symm

end rightUnit

/-- **Right unit, oracle verifier.** The oracle verifier of `s` followed by `done y` decides, on
the transcript of `s` followed by the empty transcript, as the oracle verifier of `s`. -/
theorem oracleVerifier_bind_done_decisionOn {In Mid : OracleBundle} {StmtIn P Q StmtMid : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p)
    (x : StmtIn) (d : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier fun x => (s x).bind fun y => done y (OracleMap.id Mid)).decisionOn (x, d)
        (Generic.Transcript.append p _ tr ⟨⟩) =
      (oracleVerifier s).decisionOn (x, d) tr := by
  rw [oracleVerifier_decisionOn_eq, oracleVerifier_decisionOn_eq, eval_bind_done]

/-! ### Associativity -/

section assoc

variable {m : Mode} {c : OracleScope} {Mid₁ Mid₂ Out : OracleBundle}
  {P Q R S T₁ T₂ T₃ : Type} {p₁ p₂ p₃ : m.Tree}

/-- **Associativity, evaluation.** `(s₁.bind s₂).bind s₃` on the transcript
`(tr₁ ++ tr₂) ++ tr₃` evaluates as `s₁.bind fun y => (s₂ y).bind s₃` on `tr₁ ++ (tr₂ ++ tr₃)`. -/
theorem eval_bind_assoc (s₁ : Choreo m c Mid₁ P Q T₁ p₁)
    (s₂ : T₁ → Choreo m (.base Mid₁) Mid₂ Q R T₂ p₂)
    (s₃ : T₂ → Choreo m (.base Mid₂) Out R S T₃ p₃) (d : c.bundle.Data)
    (tr₁ : Generic.Transcript m.roles p₁) (tr₂ : Generic.Transcript m.roles p₂)
    (tr₃ : Generic.Transcript m.roles p₃) :
    ((s₁.bind s₂).bind s₃).eval d
        (Generic.Transcript.append _ (fun _ => p₃)
          (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) tr₃) =
      (s₁.bind fun y => (s₂ y).bind s₃).eval d
        (Generic.Transcript.append p₁ _ tr₁
          (Generic.Transcript.append p₂ (fun _ => p₃) tr₂ tr₃)) := by
  simp only [eval_bind, List.append_assoc]

/-- **Associativity, possible outcomes.** An outcome with the transcript `(tr₁ ++ tr₂) ++ tr₃` is
possible for the joint run of `(s₁.bind s₂).bind s₃` exactly when the same outcome with the
transcript `tr₁ ++ (tr₂ ++ tr₃)` is possible for the joint run of
`s₁.bind fun y => (s₂ y).bind s₃`. -/
theorem append_mem_support_jointRunAux_bind_assoc_iff (s₁ : Choreo m c Mid₁ P Q T₁ p₁)
    (s₂ : T₁ → Choreo m (.base Mid₁) Mid₂ Q R T₂ p₂)
    (s₃ : T₂ → Choreo m (.base Mid₂) Out R S T₃ p₃) (pState : P) (d : c.bundle.Data)
    (ok : Bool) (tr₁ : Generic.Transcript m.roles p₁) (tr₂ : Generic.Transcript m.roles p₂)
    (tr₃ : Generic.Transcript m.roles p₃)
    (o : ((T₃ × Out.Data) × S) × Option (T₃ × Out.Data)) :
    ⟨Generic.Transcript.append _ (fun _ => p₃)
        (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) tr₃, o⟩ ∈
        support (((s₁.bind s₂).bind s₃).jointRunAux pState d ok) ↔
      ⟨Generic.Transcript.append p₁ _ tr₁
          (Generic.Transcript.append p₂ (fun _ => p₃) tr₂ tr₃), o⟩ ∈
        support ((s₁.bind fun y => (s₂ y).bind s₃).jointRunAux pState d ok) := by
  simp only [append_mem_support_jointRunAux_bind_iff]
  constructor
  · rintro ⟨o₁₂, ⟨o₁, h₁, h₂⟩, h₃⟩
    exact ⟨o₁, h₁, o₁₂, h₂, h₃⟩
  · rintro ⟨o₁, h₁, o₁₂, h₂, h₃⟩
    exact ⟨o₁₂, ⟨o₁, h₁, h₂⟩, h₃⟩

/-- Move the brackets of a transcript of three parts: `(tr₁ ++ tr₂) ++ tr₃` becomes
`tr₁ ++ (tr₂ ++ tr₃)`. -/
def reassoc (tr : Generic.Transcript m.roles ((p₁.append fun _ => p₂).append fun _ => p₃)) :
    Generic.Transcript m.roles (p₁.append fun _ => p₂.append fun _ => p₃) :=
  let t := Generic.Transcript.split _ (fun _ => p₃) tr
  let u := Generic.Transcript.split p₁ (fun _ => p₂) t.1
  Generic.Transcript.append p₁ (fun _ => p₂.append fun _ => p₃) u.1
    (Generic.Transcript.append p₂ (fun _ => p₃) u.2 t.2)

/-- **Associativity, joint run.** Let `d₁`, `d₂` and `d₃` sample the challenges of the three
parts. The joint run of `(s₁.bind s₂).bind s₃`, with the brackets of its transcript moved, is that
of `s₁.bind fun y => (s₂ y).bind s₃`. It is stated under samplers because the two joint runs query
the challenges of different protocols. -/
theorem withDraw_bind_assoc (d₁ : Sampler m.roles p₁) (d₂ : Sampler m.roles p₂)
    (d₃ : Sampler m.roles p₃) (s₁ : Choreo m c Mid₁ P Q T₁ p₁)
    (s₂ : T₁ → Choreo m (.base Mid₁) Mid₂ Q R T₂ p₂)
    (s₃ : T₂ → Choreo m (.base Mid₂) Out R S T₃ p₃) (pState : P) (d : c.bundle.Data) (ok : Bool) :
    (fun o => (⟨reassoc o.1, o.2⟩ : Outcome m.roles _ (fun _ => (T₃ × Out.Data) × S)
        (T₃ × Out.Data))) <$>
      withDraw (combineDraw m.roles (p₁.append fun _ => p₂) (fun _ => p₃)
        (combineDraw m.roles p₁ (fun _ => p₂) d₁ fun _ => d₂) fun _ => d₃)
        (((s₁.bind s₂).bind s₃).jointRunAux pState d ok) =
    withDraw (combineDraw m.roles p₁ (fun _ => p₂.append fun _ => p₃) d₁
        fun _ => combineDraw m.roles p₂ (fun _ => p₃) d₂ fun _ => d₃)
      ((s₁.bind fun y => (s₂ y).bind s₃).jointRunAux pState d ok) := by
  simp only [bind, withDraw_jointRunAux_bindPath, _root_.map_bind, bind_assoc,
    LawfulMonad.pure_bind, LawfulApplicative.map_pure]
  refine bind_congr fun o₁ => bind_congr fun o₂ => bind_congr fun o₃ => ?_
  simp only [reassoc, Generic.Transcript.split_append]

end assoc

/-- **Associativity, oracle verifier.** The oracle verifier of `(s₁.bind s₂).bind s₃` decides on
`(tr₁ ++ tr₂) ++ tr₃` as the oracle verifier of `s₁.bind fun y => (s₂ y).bind s₃` decides on
`tr₁ ++ (tr₂ ++ tr₃)`. -/
theorem oracleVerifier_bind_assoc_decisionOn {In Mid₁ Mid₂ Out : OracleBundle}
    {StmtIn P Q R S T₁ T₂ T₃ : Type} {p₁ p₂ p₃ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid₁ P Q T₁ p₁)
    (s₂ : T₁ → Choreo .oracle (.base Mid₁) Mid₂ Q R T₂ p₂)
    (s₃ : T₂ → Choreo .oracle (.base Mid₂) Out R S T₃ p₃) (x : StmtIn) (d : In.Data)
    (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂) (tr₃ : OracleTranscript p₃) :
    (oracleVerifier fun x => ((s₁ x).bind s₂).bind s₃).decisionOn (x, d)
        (Generic.Transcript.append _ (fun _ => p₃)
          (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) tr₃) =
      (oracleVerifier fun x => (s₁ x).bind fun y => (s₂ y).bind s₃).decisionOn (x, d)
        (Generic.Transcript.append p₁ _ tr₁
          (Generic.Transcript.append p₂ (fun _ => p₃) tr₂ tr₃)) := by
  rw [oracleVerifier_decisionOn_eq, oracleVerifier_decisionOn_eq, eval_bind_assoc]

end Interactive.Choreo
