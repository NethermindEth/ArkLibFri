/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Security.UniformQueryZK.Script
public import ArkLib.Interactive.Security.OracleZeroKnowledge

/-! # From the observed run to the view of the verifier

The zero-knowledge theorems of this folder are stated for the observed run of a script: its
honest run with an `Observation`, a function that says what the verifier sees of a transcript.
This file relates an observation to the view of the script's verifier, `Choreo.honestView`, which
holds the log of the verifier's queries.

An observation is faithful (`Observation.IsFaithful`) if a function, a `Decoder`, computes the
verifier's view and its query log from the observation. For a faithful observation,
honest-verifier zero knowledge of the observed run gives honest-verifier zero knowledge for the
view of the verifier (`ViewHVZKOn.of_hvzk`). The simulator is the simulator of the observed run
followed by the decoder.

## Main definitions

* `Decoder`, `Observation.IsFaithful`: an observation that determines the view of the verifier.
* `UniformQuery.run`, `UniformQuery.decoded`: the run of a uniform-query algorithm, and a
  simulator followed by a decoder.
* `ViewHVZKOn`: honest-verifier zero knowledge of a script, for the view of its verifier.

## Main statements

* `honestView_evalDistEq_map_extView`: the view of the honest verifier is decoded from the
  extended view of a faithful observation.
* `ViewHVZKOn.of_hvzk`: from the observed view to the verifier's view.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Interactive.UniformQueryZK

open Interactive Interactive.Choreo Interaction OracleComp

section ViewBridge

variable {X ι A P V : Type} {b : ℕ} {X₂ Q ι₂ U A₂ S O T : Type} {n t : ℕ}
  {p : OracleProtocolSpec} {Out : OracleBundle}

/-- A function that computes the view of the verifier of a script, with the log of its queries,
from what is observed of a run: the observed view, the positions of the queries to the input word
and their answers. -/
abbrev Decoder (X ι A : Type) (p : OracleProtocolSpec) (V : Type) (b : ℕ) : Type :=
  X → V → (Fin b → ι) → (Fin b → A) → OracleView (OracleSlot.word ι A).bundle p

/-- An observation is faithful if the view of the script's verifier on a transcript, with the log
of its queries, is computed from the observation by `G`. -/
def Observation.IsFaithful
    (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p)
    (obs : Observation X ι A p V b ι₂ U) (G : Decoder X ι A p V b) : Prop :=
  ∀ x y tr, (⟨toView p tr, verifierLog s x y tr⟩ : OracleView (OracleSlot.word ι A).bundle p) =
    G x (obs x y tr).1 (obs x y tr).2.1 fun i ↦ y ((obs x y tr).2.1 i)

/-- The run of a uniform-query algorithm on an oracle. -/
def UniformQuery.run [SampleableType ι] (Alg : UniformQuery X ι A n S O) (x : X) (y : ι → A) :
    ProbComp O := do
  let s ← Alg.init x
  let Q ← $ᵗ (Fin n → ι)
  Alg.decide s Q fun i ↦ y (Q i)

/-- A simulator of the observed view as a simulator of the verifier's view: it decodes its
output. -/
def UniformQuery.decoded
    (Sim : UniformQuery X ι A n T (V × ((Fin t → ι₂) × (Fin t → U)) × O)) (sel : Fin b → Fin n)
    (G : Decoder X ι A p V b) :
    UniformQuery X ι A n (X × T) (OracleView (OracleSlot.word ι A).bundle p) where
  init x := (fun s ↦ (x, s)) <$> Sim.init x
  decide s Q a := (fun r ↦ G s.1 r.1 (fun i ↦ Q (sel i)) fun i ↦ a (sel i)) <$> Sim.decide s.2 Q a

variable [SampleableType ι]

/-- The run of a decoded simulator: the decoded simulated view. -/
theorem UniformQuery.run_decoded
    (Sim : UniformQuery X ι A n T (V × ((Fin t → ι₂) × (Fin t → U)) × O)) (sel : Fin b → Fin n)
    (G : Decoder X ι A p V b) (x : X) (y : ι → A) :
    (Sim.decoded sel G).run x y =
      (fun v : ExtView V ι A b ι₂ U t O ↦ G x v.1 v.2.1.1 v.2.1.2) <$>
        Sim.simView (V := V) sel x y := by
  simp only [UniformQuery.run, UniformQuery.decoded, UniformQuery.simView, map_bind,
    bind_map_left, bind_pure_comp, Functor.map_map]

/-- **Honest-verifier zero knowledge of a script, for the view of its verifier.** The view of the
honest verifier, with the log of its queries to the input word and to the oracle messages, is at
distance at most `ζ` from the output of a simulator that makes `n` uniform queries to the input
word. -/
def ViewHVZKOn [HasUniformChallenges p]
    (s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p)
    (Sim : UniformQuery X ι A n T (OracleView (OracleSlot.word ι A).bundle p)) (x : X)
    (inp : ProbComp ((ι → A) × P)) (ζ : ℝ) : Prop :=
  discreteTVDist (inp >>= fun yw ↦ honestView s x yw.1 yw.2)
    (inp >>= fun yw ↦ Sim.run x yw.1) ≤ ζ

variable [HasUniformChallenges p] [SampleableType ι₂]

omit [SampleableType ι] in
/-- The view of the honest verifier is decoded from the extended view of a faithful
observation. -/
theorem honestView_evalDistEq_map_extView
    {s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p}
    {obs : Observation X ι A p V b ι₂ U} {G : Decoder X ι A p V b} (h : obs.IsFaithful s G)
    (ans : X₂ → U → A₂) (D : UniformQuery X₂ ι₂ A₂ t S O) (x : X) (y : ι → A) (w : P) :
    honestView s x y w =ᵈ
      (fun v : ExtView V ι A b ι₂ U t O ↦ G x v.1 v.2.1.1 v.2.1.2) <$>
        (scriptExecution s obs ans).extView D x y w := by
  rw [honestView_eq_scriptRun]
  simp only [Execution.extView, scriptExecution, map_bind, map_pure, bind_map_left]
  rw [← bind_pure_comp]
  refine EvalDistEq.bind_right _ fun r ↦ ?_
  rw [h x y r.1]
  refine (EvalDistEq.bind_const _ _).symm.trans (EvalDistEq.bind_right _ fun _ ↦ ?_)
  refine (EvalDistEq.bind_const _ _).symm.trans (EvalDistEq.bind_right _ fun _ ↦ ?_)
  exact (EvalDistEq.bind_const _ _).symm

/-- **From the observed view to the verifier's view.** If an observation is faithful,
honest-verifier zero knowledge of the observed run gives honest-verifier zero knowledge for the
view of the verifier, with the decoded simulator. -/
theorem ViewHVZKOn.of_hvzk
    {s : X → Choreo .oracle (.base (OracleSlot.word ι A).bundle) Out P Q X₂ p}
    {obs : Observation X ι A p V b ι₂ U} {G : Decoder X ι A p V b} (h_f : obs.IsFaithful s G)
    {ans : X₂ → U → A₂} {D : UniformQuery X₂ ι₂ A₂ t S O}
    {Sim : UniformQuery X ι A n T (V × ((Fin t → ι₂) × (Fin t → U)) × O)} {sel : Fin b → Fin n}
    {x : X} {inp : ProbComp ((ι → A) × P)} {ζ : ℝ}
    (h : HVZKOn (scriptExecution s obs ans) D Sim sel x inp ζ) :
    ViewHVZKOn s (Sim.decoded sel G) x inp ζ := by
  unfold ViewHVZKOn
  unfold HVZKOn at h
  refine le_trans (le_of_eq ?_) ((discreteTVDist.map_le _ _
    (fun v : ExtView V ι A b ι₂ U t O ↦ G x v.1 v.2.1.1 v.2.1.2)).trans h)
  refine discreteTVDist.congr_evalDistEq ?_ ?_
  · rw [map_bind]
    exact EvalDistEq.bind_right _ fun yw ↦
      honestView_evalDistEq_map_extView h_f ans D x yw.1 yw.2
  · rw [map_bind]
    refine EvalDistEq.bind_right _ fun yw ↦ ?_
    rw [UniformQuery.run_decoded]

end ViewBridge

end Interactive.UniformQueryZK
