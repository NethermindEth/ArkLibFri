/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptChain
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptStage

/-! # ZOOK: zero knowledge of the script

`zookExecution` is the honest execution that `zookExecution_hvzk` is stated for. This module proves
that it describes the script `zook`: the joint run of the script under uniform challenges, read
from its transcript, has the distribution of the view and the queries of `zookExecution`. Zero
knowledge of the script follows.

## Main definitions

* `readZook`: the verifier's view and its queries to the input oracle, read from a transcript of
  the script and the input word. The view contains symbols of the input word, and the transcript
  contains only the positions.
* `inputQueries`: the queries to the input word and their answers, read from an output of either
  experiment.
* `zookScript`: the joint run of the script under uniform challenges as an `Execution`.
* `zookViewSimulator`: the simulator of the verifier's view.
* `scriptInput`: a fresh input of the script, with uniform randomness as one vector.

## Main statements

* `readZook_jointRun`: the reading of the joint run of `zook` and the view and the queries of
  `zookExecution` have the same distribution, for every statement, input word and witness.
* `inputQueries_zookViewSimulator`: the queries to the input word in the simulated view are the
  queries of the simulator, with their answers.
* `zook_zeroKnowledge`: zero knowledge of the protocol `zook` (Theorem 10.2 of [CFW26]). The real
  experiment runs the script `zook`, and the bound is on a total variation distance.
* `zook_hvzk`: zero knowledge of the script `zook` (Theorem 10.2 of [CFW26]), with the simulator
  and the error of `zookExecution_hvzk`.

## Implementation notes

The statements are about the view and the queries. They do not mention the verdict of the script's
verifier; `Interaction/Completeness.lean` treats it.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo OracleComp
open scoped RightActions

/-- The rounds of a loop, as the first stages of a chain. The body is given for every round
number. -/
theorem runRounds_eq_runPrefix {m : Mode} {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type}
    {p : ℕ → m.Tree} (draw : (i : ℕ) → Sampler m.roles (p i))
    (body : (i : ℕ) → T i → Choreo m (.base (B i)) (B (i + 1)) (W i) (W (i + 1)) (T (i + 1)) (p i))
    (s : LoopState T B W 0) : ∀ n : ℕ,
    runRounds n (fun i ↦ draw i) (fun i x ↦ body i x) s =
      runPrefix (Tr := fun i ↦ Generic.Transcript m.roles (p i))
        (S := LoopState T B W) (fun i s ↦ (fun o ↦ (o.1, (o.2.1, o.2.2.isSome))) <$>
          withDraw (draw i) ((body i s.1.1.1).jointRunAux s.1.2 s.1.1.2 s.2)) s n
  | 0 => rfl
  | n + 1 => by
      have ih := runRounds_eq_runPrefix draw body s n
      rw [runPrefix, ← ih]
      simp only [bind_map_left]
      rfl

section Transfer

variable {X ι A W W' V S O T : Type} {b td n : ℕ}

/-- The extended view of an execution with trivial output, from its view and its queries. -/
theorem Execution.extView_of_trivial (E : Execution X ι A W V b Unit Unit Unit Unit Unit)
    (D : UniformQuery Unit Unit Unit td S O) (x : X) (y : ι → A) (w : W) :
    E.extView D x y w = ((fun e ↦ (e.view, e.queries)) <$> E.run x y w) >>= fun v ↦ (do
      let s ← D.init ()
      let Q ← $ᵗ (Fin td → Unit)
      let o ← D.decide s Q fun _ ↦ ()
      pure (v.1, (v.2, fun i ↦ y (v.2 i)), (Q, fun _ ↦ ()), o)) := by
  rw [bind_map_left]
  rfl

/-- Zero knowledge depends only on the distribution of the view and the queries. Let `E'` and `E`
be executions with trivial output, and let `g` read a witness of `E'` as a witness of `E`. If the
view and the queries have the same distribution in both, and `g` maps the inputs `inp'` to the
inputs `inp`, then zero knowledge of `E` on `inp` gives zero knowledge of `E'` on `inp'`. -/
theorem HVZKOn.of_run_evalDistEq [SampleableType ι]
    {E : Execution X ι A W V b Unit Unit Unit Unit Unit}
    {E' : Execution X ι A W' V b Unit Unit Unit Unit Unit}
    {D : UniformQuery Unit Unit Unit td S O}
    {Sim : UniformQuery X ι A n T (V × ((Fin td → Unit) × (Fin td → Unit)) × O)}
    {sel : Fin b → Fin n} {x : X} {inp : ProbComp ((ι → A) × W)}
    {inp' : ProbComp ((ι → A) × W')} {ζ : ℝ} (g : W' → W)
    (h_run : ∀ y w, (fun e ↦ (e.view, e.queries)) <$> E'.run x y w =ᵈ
      (fun e ↦ (e.view, e.queries)) <$> E.run x y (g w))
    (h_inp : (fun yw ↦ (yw.1, g yw.2)) <$> inp' =ᵈ inp)
    (h : HVZKOn E D Sim sel x inp ζ) : HVZKOn E' D Sim sel x inp' ζ := by
  refine (discreteTVDist.congr_evalDistEq ?_ ?_).trans_le h
  · refine _root_.EvalDistEq.trans ?_ (h_inp.bind_left _)
    rw [bind_map_left]
    refine _root_.EvalDistEq.bind_right _ fun yw ↦ ?_
    rw [Execution.extView_of_trivial, Execution.extView_of_trivial]
    exact (h_run yw.1 yw.2).bind_left _
  · refine _root_.EvalDistEq.trans ?_ (h_inp.bind_left _)
    rw [bind_map_left]

/-- A distinguisher that makes no query and has no output. -/
def noDistinguisher : UniformQuery Unit Unit Unit 0 Unit Unit where
  init _ := pure ()
  decide _ _ _ := pure ()

/-- A uniform-query algorithm with its output mapped by `g`. -/
def UniformQuery.mapOutput {O' : Type} (g : O → O') (A₀ : UniformQuery X ι A n T O) :
    UniformQuery X ι A n T O' where
  init := A₀.init
  decide s Q a := g <$> A₀.decide s Q a

/-- Zero knowledge of an execution with trivial output, without a distinguisher: the view and the
queries with their answers are close to those of the simulator. -/
theorem HVZKOn.tvDist_view_le [SampleableType ι]
    {E : Execution X ι A W V b Unit Unit Unit Unit Unit}
    {D : UniformQuery Unit Unit Unit td S O}
    {Sim : UniformQuery X ι A n T (V × ((Fin td → Unit) × (Fin td → Unit)) × O)}
    {sel : Fin b → Fin n} {x : X} {inp : ProbComp ((ι → A) × W)} {ζ : ℝ}
    (h : HVZKOn E D Sim sel x inp ζ) :
    discreteTVDist
      (inp >>= fun yw ↦ (fun e ↦ (e.view, e.queries, fun i ↦ yw.1 (e.queries i))) <$>
        E.run x yw.1 yw.2)
      (inp >>= fun yw ↦ (do
        let s ← Sim.init x
        let Q ← $ᵗ (Fin n → ι)
        let v ← (Sim.mapOutput Prod.fst).decide s Q fun i ↦ yw.1 (Q i)
        pure (v, (fun i ↦ Q (sel i)), fun i ↦ yw.1 (Q (sel i))))) ≤ ζ := by
  have h' := (discreteTVDist.map_le _ _ fun v : ExtView V ι A b Unit Unit td O ↦
    (v.1, v.2.1)).trans h
  refine (discreteTVDist.congr_evalDistEq ?_ ?_).trans_le h'
  · rw [map_bind]
    refine _root_.EvalDistEq.bind_right _ fun yw ↦ ?_
    simp only [Execution.extView, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    refine _root_.EvalDistEq.bind_right _ fun e ↦ ?_
    -- the coins of the distinguisher are discarded
    refine _root_.EvalDistEq.symm ?_
    refine _root_.EvalDistEq.trans (_root_.EvalDistEq.bind_right _ fun s ↦ ?_)
      (OracleComp.EvalDistEq.bind_const (D.init e.stmt) _)
    refine _root_.EvalDistEq.trans (_root_.EvalDistEq.bind_right _ fun Q ↦ ?_)
      (OracleComp.EvalDistEq.bind_const ($ᵗ (Fin td → Unit)) _)
    exact OracleComp.EvalDistEq.bind_const _ _
  · rw [map_bind]
    simp only [UniformQuery.simView, UniformQuery.mapOutput, map_bind, map_pure, bind_map_left]
    exact .refl _

end Transfer

section Protocol

variable {R M St₀ S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ d w td : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}

/-- The verifier's view of ZOOK and its queries to the input oracle, read from a transcript of the
script and the input word `y`. -/
def readZook (N : ℕ) (y : ι 0 → BHypercube (K 0) → Fin w → M)
    (tr : Generic.Transcript oracleRoles
      (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N)) :
    TailView ι (fun i ↦ BHypercube (K i) → Fin w → M)
        (fun i ↦ CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
          (SwitchView M (Dood i) (Dze i) (tood i)) (t i))
        (fun i ↦ BaseView R M (BHypercube (K i) → Fin w → M) Ch (2 ^ K i * ℓ i + 2 ^ K i * a i)
          (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)) (fun _ ↦ 0) t N 0 ×
      (Fin (tailQueries (fun _ ↦ 0) t N 0) → ι 0) :=
  readTail
    (Tr := fun i ↦ Generic.Transcript oracleRoles
      (stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i) (K (i + 1))
        (d + 2) (t i) (tood i)))
    (TrL := fun i ↦ Generic.Transcript oracleRoles
      (baseProtocolSpec R M (BHypercube (K i) → Fin w → M) (ι i) Ch
        (2 ^ K i * ℓ i + 2 ^ K i * a i) (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)))
    (fun _ ↦ stageView) (fun _ _ ↦ Fin.elim0) (fun _ tr ↦ (readStage tr).2.2.2)
    (fun _ ↦ readBase) N 0 y
    (ofLoop (splitLoop (m := .oracle)
      (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
        (K (i + 1)) (d + 2) (t i) (tood i)) N
      (q := baseProtocolSpec R M (BHypercube (K N) → Fin w → M) (ι N) Ch
        (2 ^ K N * ℓ N + 2 ^ K N * a N) (2 ^ K N * (p dₘ (d + 2) + r N)) (t N)) tr))

/-- The queries to the input word and their answers, `(Q_y, a_y)` in Definition 4.1 of [CFW26], in
an output of either experiment of `zook_zeroKnowledge`. With at least one stage, the queries are
those of the first code switch to the output oracle of the first sumcheck. That oracle is computed
from the input word, so the view records them with the symbols of the input word. Without stages,
they are the queries of the base case, which are listed next to the view. -/
def inputQueries : (N : ℕ) →
    TailView ι (fun i ↦ BHypercube (K i) → Fin w → M)
        (fun i ↦ CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
          (SwitchView M (Dood i) (Dze i) (tood i)) (t i))
        (fun i ↦ BaseView R M (BHypercube (K i) → Fin w → M) Ch (2 ^ K i * ℓ i + 2 ^ K i * a i)
          (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)) (fun _ ↦ 0) t N 0 ×
      (Fin (tailQueries (fun _ ↦ 0) t N 0) → ι 0) ×
      (Fin (tailQueries (fun _ ↦ 0) t N 0) → BHypercube (K 0) → Fin w → M) →
    (Fin (t 0) → ι 0) × (Fin (t 0) → BHypercube (K 0) → Fin w → M)
  | 0, o => o.2
  | _ + 1, o => o.1.1.2.1

variable [SampleableType Ch] [SampleableType R] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
  [∀ i, SampleableType (Rows R (K i) (r i))]

/-- **The script of ZOOK and its honest execution have the same distribution.** For every
statement, input word and witness, the joint run of `zook` under uniform challenges, read with
`readZook`, has the distribution of the view and the queries of `zookExecution`. The witness of
the execution is that of the script, with its randomness read as a mask and seeds. -/
theorem readZook_jointRun
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (x : M × St₀) (y : ι 0 → BHypercube (K 0) → Fin w → M)
    (wit : MaskedWitness R (K 0) (ℓ 0) (a 0) dₘ (d + 2) (r 0)) :
    (fun o ↦ readZook N y o.1) <$>
        withDraw (roles := oracleRoles)
          (uniformDraw (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N))
          (Choreo.jointRun (zook (Ch := Ch) N m Enc h_dim zeood ze S₀) x y wit) =ᵈ
      (fun e ↦ (e.view, e.queries)) <$>
        (zookExecution (Ch := Ch) N m Enc h_dim zeood ze S₀).run x y (splitWitness wit) := by
  let T (i : ℕ) := M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i
  let B (i : ℕ) := (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle
  let W (i : ℕ) := MaskedWitness R (K i) (ℓ i) (a i) dₘ (d + 2) (r i)
  let pr (i : ℕ) := stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
    (K (i + 1)) (d + 2) (t i) (tood i)
  let q (i : ℕ) := baseProtocolSpec R M (BHypercube (K i) → Fin w → M) (ι i) Ch
    (2 ^ K i * ℓ i + 2 ^ K i * a i) (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)
  let F (i : ℕ) := zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i
  let body (i : ℕ) (x : T i) : Choreo .oracle (.base (B i)) (B (i + 1)) (W i) (W (i + 1))
      (T (i + 1)) (pr i) :=
    stage m (leftForm (F i)) (rightForm (F i)) (Enc (i + 1)) (h_dim i) (zeood i) (ze i) x
  let last (i : ℕ) (x : T i) := (toBase x).bind fun y ↦
    baseCase (Ch := Ch) (t := t i) (Enc_C_flatₗ (Enc i)) (F i) y
  let step (i : ℕ) (s : LoopState T B W i) := (fun o ↦ (o.1, (o.2.1, o.2.2.isSome))) <$>
    withDraw (roles := oracleRoles) (uniformDraw (pr i))
      ((body i s.1.1.1).jointRunAux s.1.2 s.1.1.2 s.2)
  let lastRun (i : ℕ) (s : LoopState T B W i) := (fun o ↦ o.1) <$>
    withDraw (roles := oracleRoles) (uniformDraw (q i))
      ((last i s.1.1.1).jointRunAux s.1.2 s.1.1.2 s.2)
  let s : LoopState T B W 0 := (((x, y), wit), true)
  have h_chain := readTail_runTail (S := LoopState T B W) step lastRun
    (fun i s ↦ (s.1.1.1, s.1.1.2, splitWitness s.1.2))
    (fun _ ↦ stageView) (fun _ _ ↦ Fin.elim0) (fun _ tr ↦ (readStage tr).2.2.2) (fun _ ↦ readBase)
    (fun i ↦ maskedEnc (k := K i) (Enc i)) (zookPre (Ch := Ch) m Enc h_dim zeood ze S₀)
    (zookLast (Ch := Ch) m Enc h_dim zeood ze S₀)
    (fun i s ↦ by
      rw [Functor.map_map]
      exact stageView_stage m (leftForm (F i)) (rightForm (F i)) (Enc (i + 1)) (h_dim i) (zeood i)
        (ze i) s.1.1.1 s.1.1.2 s.1.2 s.2)
    (fun i s ↦ by
      rw [Functor.map_map]
      refine (congrArg (_ =ᵈ ·) (readBase_toBase (Ch := Ch) (t := t i) (Enc_C_flatₗ (Enc i)) (F i)
        s.1.1.1 s.1.1.2 s.1.2 s.2)).mp (.refl _))
    N 0 s
  refine _root_.EvalDistEq.trans ?_ h_chain
  have h_loop := withDraw_repeatUp (m := .oracle) (T := T) (B := B) (W := W) (p := pr) N
    (fun i ↦ uniformDraw (pr i)) (uniformDraw (q N)) (fun i x ↦ body i x) (last N) x wit y true
  rw [← uniformDraw_repeatProtocolSpec, runRounds_eq_runPrefix (fun i ↦ uniformDraw (pr i)) body]
    at h_loop
  have h_read := congrArg (fun z ↦ (fun o ↦ readTail
    (Tr := fun i ↦ Generic.Transcript oracleRoles (pr i))
    (TrL := fun i ↦ Generic.Transcript oracleRoles (q i))
    (fun _ ↦ stageView) (fun _ _ ↦ Fin.elim0) (fun _ tr ↦ (readStage tr).2.2.2)
    (fun _ ↦ readBase) N 0 y (ofLoop o.1)) <$> z) h_loop
  rw [Functor.map_map] at h_read
  refine (congrArg (_ =ᵈ ·) (h_read.trans ?_)).mp (.refl _)
  rw [runTail_eq_ofLoop]
  simp only [map_bind, map_pure, bind_map_left, lastRun]
  rfl

/-- The joint run of the script `zook` under uniform challenges as an honest execution. Its output
is trivial, as that of `zookExecution` is. -/
def zookScript
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    Execution (M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w 0) (ι 0)
      (BHypercube (K 0) → Fin w → M)
      (MaskedWitness R (K 0) (ℓ 0) (a 0) dₘ (d + 2) (r 0))
      (TailView ι (fun i ↦ BHypercube (K i) → Fin w → M)
        (fun i ↦ CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
          (SwitchView M (Dood i) (Dze i) (tood i)) (t i))
        (fun i ↦ BaseView R M (BHypercube (K i) → Fin w → M) Ch (2 ^ K i * ℓ i + 2 ^ K i * a i)
          (2 ^ K i * (p dₘ (d + 2) + r i)) (t i)) (fun _ ↦ 0) t N 0)
      (tailQueries (fun _ ↦ 0) t N 0) Unit Unit Unit Unit Unit where
  run x y wit := (fun o ↦ ⟨(readZook N y o.1).1, (readZook N y o.1).2, (), (), fun _ ↦ ()⟩) <$>
    withDraw (roles := oracleRoles)
      (uniformDraw (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N))
      (Choreo.jointRun (zook (Ch := Ch) N m Enc h_dim zeood ze S₀) x y wit)
  ans _ _ := ()

/-- A fresh input of the script `zook` for the message `f`: the input word is the encoding of `f`
under uniform randomness. -/
def scriptInput {A : Type} (Enc₀ : MessageWithRandomness R (ℓ 0) (a 0) (p dₘ (d + 2)) (r 0) →
    ι 0 → A) (f : Fin (2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0) → R) :
    ProbComp ((ι 0 → BHypercube (K 0) → A) ×
      MaskedWitness R (K 0) (ℓ 0) (a 0) dₘ (d + 2) (r 0)) :=
  freshInput (Function.uncurry (Enc_C_flat' Enc₀)) f

/-- **Zero knowledge of the script of ZOOK** (Theorem 10.2 of [CFW26]). It is
`zookExecution_hvzk` for the joint run of the script `zook` under uniform challenges: under the
same hypotheses, on a fresh input with a true claim, the simulator `zookSimulator` is at distance
at most `zookZKError K ζ ζze N` from the extended view of the script. -/
theorem zook_hvzk
    (N : ℕ) (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (m : Fin dₘ → M) (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i < N, ∀ ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M)) (ζ : ℕ → ℝ)
    (h_zk : ∀ i < N, IsZKEncoding
      (fun x : (Fin (ℓ i + a i + p dₘ (d + 2)) → R) × (Fin (r i) → R) ↦ Enc i (plusMessage x))
      (t i) (simC i) (ζ i))
    (h_zk_base : IsZKEncoding (maskedEnc (k := K N) (Enc N)) (t N) (rowsSim (k := K N) (simC N))
      (2 ^ K N * ζ N))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) (ζze : ℕ → ℝ)
    (h_ze : ∀ i < N, IsPrivateZeroEvader (R := R) (n := ℓ i + a i + p dₘ (d + 2) + r i)
      (zeood i) (simze i) (ζze i))
    (D : UniformQuery Unit Unit Unit td S O) (x : M × St₀)
    (f : Fin (2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0) → R) (h_x : ⟪S₀ x.2 0, f⟫ = x.1) :
    HVZKOn
      (zookScript (Ch := Ch) N m Enc h_dim zeood ze S₀) D
      (zookSimulator N m Enc h_dim zeood ze S₀ simC simze D)
      (tailSel (q := t) (bs := fun _ ↦ 0) (bb := t) (fun _ ↦ Fin.elim0) (fun _ ↦ id) N 0) x
      (scriptInput (K := K) (Enc 0) f) (zookZKError K ζ ζze N) := by
  refine HVZKOn.of_run_evalDistEq splitWitness (fun y wit ↦ ?_) ?_
    (zookExecution_hvzk N h_Ch h_d m h_m Enc h_dim zeood ze h_central_ze S₀ simC ζ h_zk h_zk_base
      simze ζze h_ze D x f h_x)
  · refine _root_.EvalDistEq.trans ?_ (readZook_jointRun N m Enc h_dim zeood ze S₀ x y wit)
    rw [zookScript, Functor.map_map]
  · -- the input of the execution has the randomness of the script, read as a mask and seeds
    simp only [scriptInput, freshInput, map_bind, map_pure]
    refine _root_.EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_left
      (SampleableType.map_uniformSample_evalDistEq_of_bijective
        (maskSeed R (K 0) dₘ (d + 2) (r 0)).bijective) _)
    rw [bind_map_left]
    exact .refl _

/-- The simulator of the script `zook`: `zookSimulator` for the distinguisher that does nothing,
with the simulated view as its only output. It gets the statement and `t 0` uniform positions of
the input word with their symbols. It does not get the message or its randomness. -/
def zookViewSimulator
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) :=
  (zookSimulator (Ch := Ch) N m Enc h_dim zeood ze S₀ simC simze noDistinguisher).mapOutput
    Prod.fst

omit [DecidableEq M] [∀ i, SampleableType (Dood i)]
  [∀ i, SampleableType (Rows R (K i) (r i))] in
/-- The queries to the input word in the output of `zookViewSimulator` are the simulator's own
queries `Q`, with the answers `ay` that it received, as Definition 4.3 of [CFW26] requires. This
holds for every output that the simulator can produce, from every state. -/
theorem inputQueries_zookViewSimulator
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) :
    let sim := zookViewSimulator (Ch := Ch) N m Enc h_dim zeood ze S₀ simC simze
    let sel := tailSel (q := t) (bs := fun _ ↦ 0) (bb := t) (fun _ ↦ Fin.elim0) (fun _ ↦ id) N 0
    ∀ s Q ay, ∀ view ∈ support (sim.decide s Q ay),
      inputQueries N (view, (fun i ↦ Q (sel i)), fun i ↦ ay (sel i)) = (Q, ay) := by
  intro sim sel s Q ay view h_view
  cases N with
  | zero => rfl
  | succ N =>
    -- the output is a projection of that of the first sumcheck simulator, which returns `(Q, ay)`
    have h_map {α β : Type} {g : α → β} {oa : ProbComp α} {b : β} (h : b ∈ support (g <$> oa)) :
        ∃ v ∈ support oa, g v = b := by
      rwa [support_map] at h
    obtain ⟨_, h₁, rfl⟩ := h_map h_view
    obtain ⟨_, h₂, rfl⟩ := h_map h₁
    obtain ⟨_, h₃, rfl⟩ := h_map h₂
    obtain ⟨_, -, h₄⟩ := (mem_support_bind_iff _ _ _).mp h₃
    obtain rfl := (mem_support_pure_iff _ _).mp h₄
    rfl

/-- **Zero knowledge of the protocol `zook`** (Theorem 10.2 of [CFW26]), stated on its script. Let
`x` be a statement and `f` a message for which the claim is true. Draw uniform randomness `rand`,
and let the input word `y` be the encoding of `f` under `rand`.

* In the real experiment the honest prover and the verifier of `zook` run on `x`, `y` and the
  witness `(f, rand)`, with uniform challenges. The output is the view of the verifier, its queries
  to `y`, and their answers.
* In the ideal experiment `zookViewSimulator` gets `x` and the symbols of `y` at `t 0` uniform
  positions. The output has the same form.

There are two conclusions:

* The two outputs are at total variation distance at most
  `∑ᵢ (2^{Kᵢ} ζᵢ + 2^{Kᵢ₊₁} ζᵢ₊₁ + ζzeᵢ)`, the sum over the stages `i < N`.
* The queries to `y` and the answers in the output of the ideal experiment, read with
  `inputQueries`, are exactly the queries of the simulator and their answers.

With at least one stage, the view contains the queries to `y`, and the list of queries next to it
is empty. Without stages, that list holds the queries, and `tailSel` selects all positions of the
simulator. The hypotheses are those of `zookExecution_hvzk`.

The theorem does not state the running time of the simulator, whereas Definition 4.3 of [CFW26] asks
for a polynomial-time one. The bound holds without this restriction, since it is on a statistical
distance and uses no computational assumption. The efficiency of `zookViewSimulator` depends on that
of the simulators `simC` and `simze`, which the hypotheses do not restrict either. -/
theorem zook_zeroKnowledge
    (N : ℕ) (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y) (h_d : 1 ≤ d)
    (m : Fin dₘ → M) (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i < N, ∀ ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (simC : ∀ i, (Fin (t i) → ι i) → ProbComp (Fin (t i) → Fin w → M))
    (ζ : ℕ → ℝ)
    (h_zk : ∀ i < N, IsZKEncoding
      (fun x : (Fin (ℓ i + a i + p dₘ (d + 2)) → R) × (Fin (r i) → R) ↦ Enc i (plusMessage x))
      (t i) (simC i) (ζ i))
    (h_zk_base : IsZKEncoding (maskedEnc (k := K N) (Enc N)) (t N) (rowsSim (k := K N) (simC N))
      (2 ^ K N * ζ N))
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M))) (ζze : ℕ → ℝ)
    (h_ze : ∀ i < N,
      IsPrivateZeroEvader (R := R)
        (n := ℓ i + a i + p dₘ (d + 2) + r i)
        (zeood i) (simze i) (ζze i))
    (x : M × St₀) (f : Fin (2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0) → R) (h_x : ⟪S₀ x.2 0, f⟫ = x.1) :
    let sim := zookViewSimulator (Ch := Ch) N m Enc h_dim zeood ze S₀ simC simze
    let sel := tailSel (q := t) (bs := fun _ ↦ 0) (bb := t) (fun _ ↦ Fin.elim0) (fun _ ↦ id) N 0
    discreteTVDist
      (do
        let rand ← $ᵗ (Fin ((K 0 + 1) * p dₘ (d + 2) + 2 ^ K 0 * r 0) → R)
        let y := Enc_C_flat' (k := K 0) (Enc 0) f rand
        let o ← withDraw (roles := oracleRoles)
          (uniformDraw (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N))
          (Choreo.jointRun (zook N m Enc h_dim zeood ze S₀) x y (f, rand))
        let v := readZook N y o.1
        pure (v.1, v.2, fun i ↦ y (v.2 i)))
      (do
        let rand ← $ᵗ (Fin ((K 0 + 1) * p dₘ (d + 2) + 2 ^ K 0 * r 0) → R)
        let y := Enc_C_flat' (k := K 0) (Enc 0) f rand
        let s ← sim.init x
        let Q ← $ᵗ (Fin (t 0) → ι 0)
        let view ← sim.decide s Q fun i ↦ y (Q i)
        pure (view, (fun i ↦ Q (sel i)), fun i ↦ y (Q (sel i)))) ≤
      ∑ i ∈ Finset.range N, (2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i)) ∧
    ∀ (y : ι 0 → BHypercube (K 0) → Fin w → M) s Q,
      ∀ view ∈ support (sim.decide s Q fun i ↦ y (Q i)),
        inputQueries N (view, (fun i ↦ Q (sel i)), fun i ↦ y (Q (sel i))) =
          (Q, fun i ↦ y (Q i)) := by
  intro sim sel
  refine ⟨?_, fun y s Q ↦ inputQueries_zookViewSimulator N m Enc h_dim zeood ze S₀ simC simze s Q
    fun i ↦ y (Q i)⟩
  have h := (zook_hvzk N h_Ch h_d m h_m Enc h_dim zeood ze h_central_ze S₀ simC ζ h_zk h_zk_base
    simze ζze h_ze noDistinguisher x f h_x).tvDist_view_le
  simp only [scriptInput, freshInput, bind_assoc, pure_bind, zookScript,
    map_eq_bind_pure_comp, Function.comp_def] at h
  exact h

end Protocol

end Zook

end Whir
