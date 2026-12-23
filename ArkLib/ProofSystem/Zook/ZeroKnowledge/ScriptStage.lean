/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Protocol
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Protocol
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptRounds

/-! # ZOOK: the script and the honest execution of a stage and of the base case

The zero-knowledge theorems of ZOOK [CFW26] are about honest executions, which are written out as
probabilistic computations. This module relates them to the scripts. The joint run of a script
under uniform challenges, read from its transcript, has the distribution of the honest execution.
The statements hold for every statement, input word, witness and running verdict.

## Main statements

* `readBase_toBase`: the base case on an interleaved code. The two sides are equal as programs.
* `readSwitch_codeSwitch`: the code switch.
* `readStage_stage_flat`: a stage, with the randomness of the new encoding as one vector.
* `stageView_stage`: a stage against `Execution.fresh (stagePre …)`, with the randomness of the new
  encoding as a mask and the seeds of the rows (`splitWitness`).

A script and its execution sample in a different order: the prover of the code switch draws the
randomness of the new encoding before the challenges, and the execution draws it at the end. This
is why the last three statements are equalities of distributions.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo OracleComp
open scoped RightActions

section Base

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»]
  [SampleableType R] [SampleableType ι] {Ch : Set R} [SampleableType Ch]

/-- The view of the base case and the queries, read from a transcript. -/
def readBase {ℓ r t : ℕ} :
    Generic.Transcript oracleRoles (baseProtocolSpec R M «Σ» ι Ch ℓ r t) →
      BaseView R M «Σ» Ch ℓ r t × (Fin t → ι)
  | ⟨g, μt, γ, ans, Q, _⟩ => ((γ, fun i ↦ g (Q i), μt, ans), Q)

/-- The joint run of the base case under uniform challenges, read from its transcript, is its
honest execution. -/
theorem readBase_baseCase {ℓ r t : ℕ} (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) (x : M × St)
    (y : ι → «Σ») (wit : (Fin ℓ → R) × (Fin r → R)) (ok : Bool) :
    (fun o ↦ readBase o.1) <$>
        withDraw (roles := oracleRoles) (uniformDraw (baseProtocolSpec R M «Σ» ι Ch ℓ r t))
          ((baseCase (Ch := Ch) (t := t) Enc_C sl x).jointRunAux wit y ok) =
      (fun e ↦ (e.view, e.queries)) <$>
        (baseExecution (Ch := Ch) (t := t) Enc_C sl).run x y wit := by
  obtain ⟨μ, st⟩ := x
  simp only [baseCase, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure,
    withDraw_bind, withDraw_pure, withDraw_liftUnif, withDraw_uniformDraw_message,
    withDraw_uniformDraw_oracle, withDraw_uniformDraw_challenge,
    withDraw_uniformDraw_drawRootChal, baseExecution, bind_assoc, map_bind, map_pure,
    bind_map_left]
  rfl

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»]
  [DecidableEq «Σ»] [SampleableType R] [SampleableType ι] [SampleableType Ch] in
/-- `toBase` only rewrites the witness. -/
theorem jointRunAux_toBase_bind {K ℓ a dₘ dₛ r : ℕ} {Out : OracleBundle} {W' StmtOut : Type}
    {q : Interactive.OracleProtocolSpec}
    (f : M × St → Choreo .oracle (.base (wordSlot ι (BHypercube K → «Σ»)).bundle) Out
      (FlatWitness R K ℓ a (p dₘ dₛ) r) W' StmtOut q)
    (x : M × St) (y : ι → BHypercube K → «Σ») (wit : MaskedWitness R K ℓ a dₘ dₛ r) (ok : Bool) :
    ((toBase x).bind f).jointRunAux wit y ok =
      (f x).jointRunAux (wit.1, interpretRandomness wit.2) y ok := by
  simp only [toBase, withInputOracles, Choreo.bind, Choreo.bindPath,
    Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure, pure_bind,
    Choreo.jointRunAux_verifierRun, VerifierComp.eval_monadPure, List.all_nil, Bool.and_true]
  exact Choreo.jointRunAux_mapBundle _ _ _ _ _

/-- The base case of ZOOK on an interleaved code, with the statement and the witness of the last
stage: the joint run under uniform challenges, read from its transcript, is the honest
execution. -/
theorem readBase_toBase {K ℓ a dₘ dₛ r t : ℕ}
    (Enc_C : Encoding R (2 ^ K * ℓ + 2 ^ K * a) (2 ^ K * (p dₘ dₛ + r)) ι (BHypercube K → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) (x : M × St) (y : ι → BHypercube K → «Σ»)
    (wit : MaskedWitness R K ℓ a dₘ dₛ r) (ok : Bool) :
    (fun o ↦ readBase o.1) <$>
        withDraw (roles := oracleRoles)
          (uniformDraw (baseProtocolSpec R M (BHypercube K → «Σ») ι Ch _ _ t))
          (((toBase x).bind fun y ↦ baseCase (Ch := Ch) (t := t) Enc_C sl y).jointRunAux wit y
            ok) =
      (fun e ↦ (e.view, e.queries)) <$>
        (baseExecution (Ch := Ch) (t := t) Enc_C sl).run x y
          (wit.1, flatRand (witnessMask wit) (witnessSeed wit)) := by
  rw [jointRunAux_toBase_bind]
  exact readBase_baseCase Enc_C sl x y (wit.1, interpretRandomness wit.2) ok

end Base

section Switch

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Ring R] [AddCommGroup M]
  [Module Rᵐᵒᵖ M] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze] {ℓ r rood r' w t tood : ℕ}

/-- The view of the code switch, the queries and the new word, read from a transcript. -/
def readSwitch :
    Generic.Transcript oracleRoles (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood) →
      SwitchView M Dood Dze tood × (Fin t → ι) × (ι' → «Σ'»)
  | ⟨g, ρood, ys, ⟨Q, ρ⟩, _⟩ => ((ρood, ys, ρ), Q, g)

/-- The joint run of the code switch under uniform challenges has the distribution of its honest
execution. The execution samples the randomness of the new encoding after the challenges, and the
script before them. -/
theorem readSwitch_codeSwitch
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W')
    (x : M × St) (y : ι → Fin w → M) (wit : (Fin ℓ → R) × (Fin r → R)) (ok : Bool) :
    (fun o ↦ (readSwitch o.1, o.2.1)) <$>
        withDraw (roles := oracleRoles)
          (uniformDraw (codeSwitchProtocolSpec M «Σ'» ι ι' Dood Dze t tood))
          ((codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next x).jointRunAux wit y ok) =ᵈ
      (do
        let a ← switchPre id zeood ze x y wit
        let rnd ← $ᵗ (Fin r' → R)
        pure ((a.1, a.2.1, Enc_C' (a.2.2.2, rnd)),
          ((a.2.2.1, Enc_C' (a.2.2.2, rnd)), next (a.2.2.2, rnd)))) := by
  obtain ⟨μ, st⟩ := x
  simp only [codeSwitch, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure,
    withDraw_bind, withDraw_pure, withDraw_liftUnif, withDraw_uniformDraw_message,
    withDraw_uniformDraw_oracle, withDraw_uniformDraw_challenge,
    withDraw_uniformDraw_drawRootChal, switchPre, bind_assoc,
    map_bind, map_pure, SampleableType.uniformSample_prod_eq_bind,
    VerifierComp.eval_monadBind, VerifierComp.eval_monadPure]
  refine _root_.EvalDistEq.bind_right _ fun fr ↦ ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine _root_.EvalDistEq.bind_right _ fun ρood ↦ ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine _root_.EvalDistEq.bind_right _ fun Q ↦ ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine _root_.EvalDistEq.bind_right _ fun ρ ↦ ?_
  refine _root_.EvalDistEq.bind_right _ fun rnd ↦ ?_
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  exact .refl _

end Switch

section Stage

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {K ℓ a dₘ dₛ r w : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- The joint run of the mask round under a uniform challenge. -/
theorem withDraw_maskRound [SampleableType Ch] (m : Fin dₘ → M) (μ : M) (st : St)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) (wit : MaskedWitness R K ℓ a dₘ dₛ r)
    (ok : Bool) :
    withDraw (roles := oracleRoles) (uniformDraw (maskProtocolSpec M Ch))
      ((maskRound (ι := ι) («Σ» := «Σ») m (μ, st)).jointRunAux wit y ok) = (do
      let ε ← $ᵗ Ch
      let μt := ∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)
      let out := ((((μt + μ <• (ε : R), st, ε), (Fin.elim0 : Fin 0 → Ch)), y) :
        RoundStatement M St Ch 0 × _)
      pure ⟨⟨μt, ε, ⟨⟩⟩, (out, initWitness wit), if ok then some out else none⟩) := by
  simp only [maskRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure,
    withDraw_bind, withDraw_pure, withDraw_uniformDraw_message,
    withDraw_uniformDraw_drawRootChal, bind_assoc, VerifierComp.eval_monadPure, List.all_nil,
    Bool.and_true]
  rfl

omit [DecidableEq M] in
/-- `foldOutput` and `toSwitch` have no message and no challenge: they rewrite the statement, fold
the oracle along the challenges and read the folded state as a message of `C^{+p}`. -/
theorem jointRunAux_foldOutput_toSwitch_bind {Out : OracleBundle} {W' StmtOut : Type}
    {q : Interactive.OracleProtocolSpec} (m : Fin dₘ → M)
    (f : M × SumcheckState M St R Ch K dₘ → Choreo .oracle (.base (wordSlot ι (Fin w → M)).bundle)
      Out ((Fin (ℓ + a + p dₘ dₛ) → R) × (Fin r → R)) W' StmtOut q)
    (μ : M) (st : St) (ε : Ch) (γ : Fin K → Ch)
    (y : (interleavedSlot ι (Fin w → M) (K + 0)).bundle.Data) (wit : FoldedWitness R ℓ a dₘ dₛ r)
    (ok : Bool) :
    ((foldOutput m ((μ, st, ε), γ)).bind fun y ↦ (toSwitch y).bind f).jointRunAux wit y ok =
      (f (μ, ((st, γ), ε), (fun i ↦ (γ i : R), m))).jointRunAux (plusWitness wit)
        (fun z ↦ fold K y (fun i ↦ (γ i : R)) z Fin.elim0) ok := by
  simp only [foldOutput, toSwitch, withInputOracles, Choreo.bind, Choreo.bindPath,
    Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure, pure_bind,
    Choreo.jointRunAux_verifierRun, VerifierComp.eval_monadPure, List.all_nil, Bool.and_true]
  refine (Choreo.jointRunAux_mapBundle _ _ _ _ _).trans ?_
  simp only [Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure, pure_bind,
    Choreo.jointRunAux_verifierRun, VerifierComp.eval_monadPure, List.all_nil, Bool.and_true]
  exact Choreo.jointRunAux_mapBundle _ _ _ _ _

/-- **The sumcheck loop and what follows it, under uniform challenges.** The challenges are a
uniform tuple `γ`, and the tail starts from the claim and the folded state at `γ`. -/
theorem splitLoop_sumcheck [SampleableType Ch] {Out : OracleBundle} {W' StmtOut : Type}
    {q : Interactive.OracleProtocolSpec} [HasUniformChallenges q] (m : Fin dₘ → M)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (tail : RoundStatement M St Ch K → Choreo .oracle
      (.base (interleavedSlot ι «Σ» (K + 0)).bundle) Out (FoldedWitness R ℓ a dₘ dₛ r) W' StmtOut q)
    (μ : M) (st : St) (ε : Ch) (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data)
    (wit : FoldedWitness R ℓ a dₘ dₛ r) (ok : Bool) :
    ∃ flag : (Fin K → Ch) → Bool,
      (fun o ↦ (splitLoop (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch dₛ) K (q := q) o.1,
          o.2)) <$> withDraw (roles := oracleRoles)
          (uniformDraw (repeatProtocolSpec (fun _ ↦ roundProtocolSpec M Ch dₛ) K q))
          ((repeatUp K (T := fun j ↦ RoundStatement M St Ch j)
            (B := fun _ ↦ (interleavedSlot ι «Σ» (K + 0)).bundle)
            (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r) (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
            (fun j x ↦ sumcheckRound m sl slₐ j x) tail
            ((μ, st, ε), (Fin.elim0 : Fin 0 → Ch))).jointRunAux wit y ok) =ᵈ
        (do
          let γ ← $ᵗ (Fin K → Ch)
          let o ← withDraw (roles := oracleRoles) (uniformDraw q)
            ((tail ((claimAfter μ (roundPoly m sl slₐ st ε wit γ) γ, st, ε), γ)).jointRunAux
              (foldAll K wit γ) y (flag γ))
          pure (((fun i ↦ ⟨roundPoly m sl slₐ st ε wit γ i, γ i, ⟨⟩⟩ :
            (i : Fin K) → Generic.Transcript oracleRoles (roundProtocolSpec M Ch dₛ)), o.1),
              o.2)) := by
  obtain ⟨flag, h⟩ := runRounds_sumcheckRound (ι := ι) («Σ» := «Σ») m sl slₐ μ st ε y wit ok K
  refine ⟨flag, ?_⟩
  rw [uniformDraw_repeatProtocolSpec, withDraw_repeatUp]
  refine (_root_.EvalDistEq.bind_left h _).trans ?_
  rw [bind_assoc]
  refine _root_.EvalDistEq.bind_right _ fun γ ↦ ?_
  rw [pure_bind]
  exact .refl _

end Stage

section FullStage

variable {R M «Σ₂» ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M] {K K' ℓ a r ℓ' a' r' rood dₘ d w t tood : ℕ} {Ch : Set R}

/-- The view of the sumcheck, the view of the code switch, the queries and the new word, read from
a transcript of a stage. -/
def readStage
    (tr : Generic.Transcript oracleRoles
      (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)) :
    SumcheckView M Ch K d ×
      (SwitchView M Dood Dze tood × (Fin t → ι) × (ι' → BHypercube K' → «Σ₂»)) :=
  let u := Generic.Transcript.split (maskProtocolSpec M Ch) _ tr
  let v := splitLoop K (m := .oracle) (p := fun _ ↦ roundProtocolSpec M Ch (d + 2))
    (q := codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood) u.2
  ((u.1.1, u.1.2.1, fun j ↦ (v.1 j).2.1, fun j ↦ (v.1 j).1), readSwitch v.2)

variable [SampleableType Ch] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze]

/-- **The script of a stage under uniform challenges**, read from its transcript: the view of the
sumcheck, then the code switch on the output of the sumcheck, with flat randomness for the new
encoding. -/
theorem readStage_stage_flat
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → BHypercube K → Fin w → M) (wit : MaskedWitness R K ℓ a dₘ (d + 2) r)
    (ok : Bool) :
    (fun o ↦ (readStage o.1, o.2.1)) <$>
        withDraw (roles := oracleRoles)
          (uniformDraw (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood))
          ((stage (ι := ι) (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze x).jointRunAux wit y ok) =ᵈ
      (do
        let ε ← $ᵗ Ch
        let γ ← $ᵗ (Fin K → Ch)
        let v := maskView m (witnessMask wit) ε γ (sumcheckClaim (d := d) m sl slₐ x wit.1 ε γ)
        let b ← switchPre id zeood ze (sumcheckStmt m x v)
          (fun q ↦ sumcheckAns (sumcheckStmt m x v) (y q))
          (sumcheckWit (wit.1, (witnessMask wit, witnessSeed wit)) v)
        let rnd ← $ᵗ (Fin ((K' + 1) * p dₘ (d + 2) + 2 ^ K' * r') → R)
        let enc := castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))
        pure ((v, b.1, b.2.1, enc (b.2.2.2, rnd)),
          ((b.2.2.1, enc (b.2.2.2, rnd)),
            ((fun i ↦ b.2.2.2 (Fin.cast h_dim.symm i), rnd) :
              MaskedWitness R K' ℓ' a' dₘ (d + 2) r')))) := by
  obtain ⟨μ, st⟩ := x
  let tail (x : RoundStatement M St Ch K) := (foldOutput (ι := ι) («Σ» := Fin w → M)
    (ℓ := ℓ) (a := a) (dₛ := d + 2) (r := r) m x).bind fun y ↦ (toSwitch y).bind
      (codeSwitch (t := t) (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
        (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)))
  change _ <$> withDraw (roles := oracleRoles) _ (((maskRound m (μ, st)).bindPath fun _ ↦
    repeatUp K (T := fun j ↦ RoundStatement M St Ch j)
      (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
      (W := fun _ ↦ FoldedWitness R ℓ a dₘ (d + 2) r)
      (p := fun _ ↦ roundProtocolSpec M Ch (d + 2)) (fun j x ↦ sumcheckRound m sl slₐ j x)
      tail).jointRunAux wit y ok) =ᵈ _
  rw [withDraw_uniformDraw_bindPath, withDraw_maskRound]
  simp only [bind_assoc, pure_bind]
  refine _root_.EvalDistEq.trans (.of_forall_prEvent_eq fun p ↦ by rw [map_bind]) ?_
  refine _root_.EvalDistEq.bind_right _ fun ε ↦ ?_
  let μt : M := ∑ b : BHypercube K, U (witnessMask wit) m (b : Fin K → R)
  obtain ⟨flag, h⟩ := splitLoop_sumcheck (ι := ι) m sl slₐ tail (μt + μ <• (ε : R)) st ε y
    (initWitness wit) (if ok then
      some ((((μt + μ <• (ε : R), st, ε), (Fin.elim0 : Fin 0 → Ch)), y) :
        RoundStatement M St Ch 0 × (interleavedSlot ι (Fin w → M) (K + 0)).bundle.Data)
      else none).isSome
  let G (o : (((i : Fin K) → Generic.Transcript oracleRoles (roundProtocolSpec M Ch (d + 2))) ×
      Generic.Transcript oracleRoles
        (codeSwitchProtocolSpec M (BHypercube K' → «Σ₂») ι ι' Dood Dze t tood)) ×
      ((((M × StageState M St R Ch ι Dood Dze K dₘ t tood w) ×
        (wordSlot ι' (BHypercube K' → «Σ₂»)).bundle.Data) ×
          MaskedWitness R K' ℓ' a' dₘ (d + 2) r') ×
        Option ((M × StageState M St R Ch ι Dood Dze K dₘ t tood w) ×
          (wordSlot ι' (BHypercube K' → «Σ₂»)).bundle.Data))) :=
    ((((μt, ε, fun j ↦ (o.1.1 j).2.1, fun j ↦ (o.1.1 j).1) : SumcheckView M Ch K d),
      readSwitch o.1.2), o.2.1)
  refine _root_.EvalDistEq.trans ?_ ((h.map G).trans ?_)
  · rw [Functor.map_map, map_bind, map_eq_bind_pure_comp]
    refine _root_.EvalDistEq.bind_right _ fun o ↦ ?_
    rw [map_pure]
    simp only [readStage, Generic.Transcript.split_append]
    exact .refl _
  · rw [map_bind]
    refine _root_.EvalDistEq.bind_right _ fun γ ↦ ?_
    simp only [tail]
    rw [jointRunAux_foldOutput_toSwitch_bind, map_bind]
    simp only [map_pure]
    -- the view, the claim and the oracle of the script are those of the execution
    have h_view : maskView m (witnessMask wit) ε γ
        (sumcheckClaim (d := d) m sl slₐ (μ, st) wit.1 ε γ) =
        (μt, ε, γ, roundPoly m sl slₐ st ε (initWitness wit) γ) := by
      rw [maskView, maskRounds_add_sumcheckClaim m sl slₐ (μ, st) wit.1 (witnessMask wit)
        (witnessSeed wit) ε γ, honestRounds_elim0, ← sum_U]
    simp only [h_view]
    have h_oracle (S : M × SumcheckState M St R Ch K dₘ) :
        (fun q ↦ sumcheckAns S (y q)) = fun z ↦ fold K y S.2.2.1 z Fin.elim0 :=
      funext fun z ↦ sumcheckAns_eq_fold S y z
    simp only [h_oracle, sumcheckStmt, finalClaim_eq]
    have h_switch := (readSwitch_codeSwitch (t := t)
      (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
      (fun x ↦ ((fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2) :
        MaskedWitness R K' ℓ' a' dₘ (d + 2) r'))
      (claimAfter (μt + μ <• (ε : R)) (roundPoly m sl slₐ st ε (initWitness wit) γ) γ,
        ((st, γ), ε), (fun i ↦ (γ i : R), m))
      (fun z ↦ fold K y (fun i ↦ (γ i : R)) z Fin.elim0)
      (plusWitness (foldAll K (initWitness wit) γ)) (flag γ)).map fun u ↦
        ((((μt, ε, γ, roundPoly m sl slₐ st ε (initWitness wit) γ) : SumcheckView M Ch K d), u.1),
          u.2)
    rw [Functor.map_map] at h_switch
    refine _root_.EvalDistEq.trans ?_ (h_switch.trans ?_)
    · rw [map_eq_bind_pure_comp]
      exact .refl _
    · simp only [map_bind, map_pure]
      exact .refl _

/-- The witness of a script as the witness of an execution: the randomness of the interleaved
code is read as a mask and the seeds of the rows. -/
def splitWitness {k ℓ a dₘ dₛ r : ℕ} (wit : MaskedWitness R k ℓ a dₘ dₛ r) :
    (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ dₛ × Rows R k r) :=
  (wit.1, maskSeed R k dₘ dₛ r wit.2)

/-- The view of a stage of `Execution`, from a transcript of the script and the input word `y`. -/
def stageView (y : ι → BHypercube K → Fin w → M)
    (tr : Generic.Transcript oracleRoles
      (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood)) :
    CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M) (SwitchView M Dood Dze tood) t :=
  let u := readStage tr
  (u.1, (u.2.2.1, fun i ↦ y (u.2.2.1 i)), u.2.1)

variable [SampleableType (Rows R K' r')]

/-- **The script and the honest execution of a stage have the same distribution.** In the joint
run of the script under uniform challenges, take the view of the verifier, the new word, the
output statement and the output witness. Their joint distribution is that of the honest execution
of the stage, with the randomness of the witnesses read as masks and seeds. -/
theorem stageView_stage
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ (d + 2)) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → BHypercube K → Fin w → M) (wit : MaskedWitness R K ℓ a dₘ (d + 2) r)
    (ok : Bool) :
    (fun o ↦ ((stageView y o.1, (Fin.elim0 : Fin 0 → ι), (readStage o.1).2.2.2),
        (o.2.1.1.1, o.2.1.1.2, splitWitness o.2.1.2))) <$>
        withDraw (roles := oracleRoles)
          (uniformDraw (stageProtocolSpec M «Σ₂» ι ι' Ch Dood Dze K K' (d + 2) t tood))
          ((stage (ι := ι) (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze x).jointRunAux wit y ok) =ᵈ
      (fun e ↦ ((e.view, e.queries, e.under), (e.stmt, e.under, e.wit))) <$>
        (Execution.fresh (stagePre (Ch := Ch) m sl slₐ (fun G i ↦ G (Fin.cast h_dim.symm i))
          zeood ze) (maskedEnc Enc_C₂)).run x y (splitWitness wit) := by
  have h := (readStage_stage_flat (ι := ι) (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze x y wit
    ok).map fun u ↦ (((u.1.1, (u.1.2.2.1, fun i ↦ y (u.1.2.2.1 i)), u.1.2.1),
      (Fin.elim0 : Fin 0 → ι), u.1.2.2.2), (u.2.1.1, u.2.1.2, splitWitness u.2.2))
  rw [Functor.map_map] at h
  refine h.trans ?_
  simp only [Execution.fresh, stagePre, sumcheckExecution, switchPre, map_bind, map_pure,
    bind_assoc, pure_bind]
  refine _root_.EvalDistEq.bind_right _ fun ε ↦ _root_.EvalDistEq.bind_right _ fun γ ↦
    _root_.EvalDistEq.bind_right _ fun ood ↦ _root_.EvalDistEq.bind_right _ fun ρood ↦
    _root_.EvalDistEq.bind_right _ fun Q ↦ _root_.EvalDistEq.bind_right _ fun ρ ↦ ?_
  refine _root_.EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_left
    (SampleableType.map_uniformSample_evalDistEq_of_bijective
      (maskSeed R K' dₘ (d + 2) r').bijective) _)
  rw [bind_map_left]
  exact .refl _

end FullStage

end Zook

end Whir
