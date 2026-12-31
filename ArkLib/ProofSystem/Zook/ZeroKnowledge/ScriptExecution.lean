/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitch
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptRun
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.View

/-! # ZOOK: the observed execution of a script

An `Execution` is the honest run of an oracle reduction with what is observed of it. This file
derives it from a `Choreo` script: the run is the script's own honest run, and an `Observation`
says what the verifier sees of a transcript.

An observation is a parameter, not a consequence of the script. It must contain everything that
the verifier reads: a zero-knowledge statement for a smaller observation is weaker. No theorem
here relates an observation to the query log of the script's verifier.

## Main definitions

* `Observation`: the verifier's view of a transcript, its queries to the input word, and the data
  under each position of the output word.
* `scriptExecution`: the honest execution of a script, as it is observed.
* `Observation.comp`: the observation of a composition.

## Main statements

* `scriptExecution_bind`: the observed execution of `s₁.bind s₂` is `Execution.comp` of the
  observed executions.
* `HVZKOn.of_run_evalDistEq`: honest-verifier zero knowledge depends on an execution only
  through the distribution of its runs.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp

variable {X ι A P V : Type} {b : ℕ} {X₂ Q ι₂ U₁ A₂ V₂ X₃ R ι₃ U₂ A₃ : Type} {b₂ : ℕ}
  {p p₁ p₂ : OracleProtocolSpec} {Out : OracleBundle}

/-- What is observed of a run of a script on a word: the verifier's view, its queries to the input
word, and the data under each position of the output word. -/
abbrev Observation (X ι A : Type) (p : OracleProtocolSpec) (V : Type) (b : ℕ) (ι' U : Type) :
    Type :=
  X → (ι → A) → OracleTranscript p → V × (Fin b → ι) × (ι' → U)

/-- The honest execution of a script on an input word, as it is observed. -/
def scriptExecution [HasUniformChallenges p]
    (s : X → Choreo .oracle (.base (wordSlot ι A).bundle) Out P Q X₂ p)
    (obs : Observation X ι A p V b ι₂ U₁) (ans : X₂ → U₁ → A₂) :
    Execution X ι A P V b X₂ Q ι₂ U₁ A₂ where
  run x y w := (fun r ↦ ⟨(obs x y r.1).1, (obs x y r.1).2.1, ((s x).evalClaim y r.1).1, r.2,
    (obs x y r.1).2.2⟩) <$> scriptRun s x y w
  ans := ans

/-- The observation of a composition: the view and the queries of the first script, the queries of
the second with the data under them, and the view of the second. -/
def Observation.comp
    (s₁ : X → Choreo .oracle (.base (wordSlot ι A).bundle) (wordSlot ι₂ A₂).bundle P Q X₂ p₁)
    (obs₁ : Observation X ι A p₁ V b ι₂ U₁) (obs₂ : Observation X₂ ι₂ A₂ p₂ V₂ b₂ ι₃ U₂) :
    Observation X ι A (PFunctor.FreeM.append p₁ fun _ ↦ p₂) (CompView V ι₂ U₁ V₂ b₂) b ι₃ U₂ :=
  fun x y tr ↦
    let trs := Generic.Transcript.split p₁ (fun _ ↦ p₂) tr
    let o₁ := obs₁ x y trs.1
    let mid := (s₁ x).evalClaim y trs.1
    let o₂ := obs₂ mid.1 mid.2 trs.2
    ((o₁.1, (o₂.2.1, fun i ↦ o₁.2.2 (o₂.2.1 i)), o₂.1), o₁.2.1, o₂.2.2)

/-- **The observed execution of a composition** is the composition of the observed executions,
when the output word of the first script is read off the data under it. -/
theorem scriptExecution_bind [HasUniformChallenges p₁] [HasUniformChallenges p₂]
    (s₁ : X → Choreo .oracle (.base (wordSlot ι A).bundle) (wordSlot ι₂ A₂).bundle P Q X₂ p₁)
    (s₂ : X₂ → Choreo .oracle (.base (wordSlot ι₂ A₂).bundle) Out Q R X₃ p₂)
    (obs₁ : Observation X ι A p₁ V b ι₂ U₁) (ans₁ : X₂ → U₁ → A₂)
    (obs₂ : Observation X₂ ι₂ A₂ p₂ V₂ b₂ ι₃ U₂) (ans₂ : X₃ → U₂ → A₃)
    (h : ∀ x y tr, ((s₁ x).evalClaim y tr).2 =
      fun q ↦ ans₁ ((s₁ x).evalClaim y tr).1 ((obs₁ x y tr).2.2 q)) :
    scriptExecution (fun x ↦ (s₁ x).bind s₂) (obs₁.comp s₁ obs₂) ans₂ =
      (scriptExecution s₁ obs₁ ans₁).comp (scriptExecution s₂ obs₂ ans₂) := by
  unfold scriptExecution Execution.comp
  congr 1
  funext x y w
  rw [scriptRun_bind]
  simp only [map_bind, bind_map_left, map_pure]
  refine bind_congr fun r₁ ↦ ?_
  rw [← h x y r₁.1]
  refine bind_congr fun r₂ ↦ ?_
  simp only [Observation.comp, Generic.Transcript.split_append, evalClaim]
  rw [eval_bind (s₁ x) s₂ y r₁.1 r₂.1]

section Congr

variable {X ι₁ A₁ W₁ V₁ X₂ W₂ ι₂ U₂ A₂ S O T : Type} {b n t₂ : ℕ}

/-- Honest-verifier zero knowledge depends on an execution only through the distribution of its
runs. -/
theorem HVZKOn.of_run_evalDistEq [SampleableType ι₁] [SampleableType ι₂]
    {E E' : Execution X ι₁ A₁ W₁ V₁ b X₂ W₂ ι₂ U₂ A₂} {D : UniformQuery X₂ ι₂ A₂ t₂ S O}
    {Sim : UniformQuery X ι₁ A₁ n T (V₁ × ((Fin t₂ → ι₂) × (Fin t₂ → U₂)) × O)}
    {sel : Fin b → Fin n} {x : X} {inp : ProbComp ((ι₁ → A₁) × W₁)} {ζ : ℝ}
    (h_ans : E'.ans = E.ans) (h_run : ∀ y w, E'.run x y w =ᵈ E.run x y w)
    (h : HVZKOn E D Sim sel x inp ζ) : HVZKOn E' D Sim sel x inp ζ := by
  unfold HVZKOn at h ⊢
  refine le_of_eq_of_le (discreteTVDist.congr_evalDistEq
    (EvalDistEq.bind_right _ fun yw ↦ ?_) EvalDistEq.rfl) h
  simp only [Execution.extView, h_ans]
  exact (h_run yw.1 yw.2).bind_left _

end Congr

end Zook
