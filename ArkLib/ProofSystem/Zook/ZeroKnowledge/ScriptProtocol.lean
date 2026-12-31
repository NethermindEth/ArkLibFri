/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.Protocol
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptBase
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptLoop
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.ScriptStage

/-! # ZOOK: zero knowledge of the script

Theorem 10.2 of [CFW26] for the script `zook`: `N` stages, then `toBase` and the base case. The
statement is about the honest run of the script itself, with the observation `zookObservation`.

The observation is built from those of the parts: `stageObservation` for each stage and
`baseObservation` for the base case, joined by `loopObservation`. It is a definition. No theorem
here relates it to the query log of the script's verifier.

## The last code

[CFW26] gives the last code no mask (`p_n := 0`) and no interleaving (`k_n := 0`), and asks that
its encoding is zero-knowledge with no spare coordinate. Here every code has a mask of length `p`,
and the base case runs on the interleaved code of level `N`. The hypothesis `h_zk_base` of
`zook_hvzk` is zero knowledge of this interleaved encoding under a uniform mask and uniform seeds.
For `K N = 0` there is one row and its mask is uniform, so the hypothesis asks for zero knowledge
of `Enc N` under uniform randomness, as [CFW26] does.

## Main definitions

* `zookObservation`: what the verifier sees of ZOOK.
* `zookSimulator`, `zookZKError`: the simulator of ZOOK and its error.

## Main statements

* `scriptRun_toBase`: the glue script `toBase` makes no move.
* `toBase_bind_baseCase_hvzk`: the last reduction of ZOOK is perfectly honest-verifier
  zero-knowledge on true claims and fresh input words.
* `zook_hvzk`: the script `zook` is honest-verifier zero-knowledge on true claims and fresh input
  words, with the simulator `zookSimulator` and error `zookZKError`.

## Correspondence with [CFW26]

* `zookSimulator`, `zookZKError`, `zook_hvzk`: the zero-knowledge part of Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook
open Interactive Interactive.Choreo Interaction OracleComp
open scoped RightActions

section Tail

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»] [SampleableType R] [SampleableType ι]
  {K ℓ a r dₘ dₛ t : ℕ} {Ch : Set R} [SampleableType Ch]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»]
  [DecidableEq «Σ»] [SampleableType R] [SampleableType ι] in
/-- The honest run of `toBase`: no move. -/
theorem scriptRun_toBase (x : M × St) (y : InterleavedWord ι «Σ» (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ dₛ r) :
    scriptRun (toBase (R := R) (ι := ι) («Σ» := «Σ») (M := M) (St := St) (K := K) (ℓ := ℓ)
      (a := a) (dₘ := dₘ) (dₛ := dₛ) (r := r)) x y wit =
      pure (PUnit.unit, (wit.1, interpretRandomness wit.2)) := by
  simp only [scriptRun, coreRun, toBase, withInputOracles, drawnRunAux_finish,
    drawnRunAux_proverUpdate, pure_bind, map_pure]

/-- The observed run of `toBase` followed by the base case is that of the base case, on the
witness with the randomness of the rows. -/
theorem toBase_bind_baseCase_run
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (S : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) (x : M × St) (y : InterleavedWord ι «Σ» (K + 0))
    (wit : MaskedWitness R K ℓ a dₘ dₛ r) :
    (scriptExecution
      (p := baseProtocolSpec R M (BHypercube K → «Σ») ι Ch (2 ^ K * ℓ + 2 ^ K * a)
        (2 ^ K * (p dₘ dₛ + r)) t)
      (fun x ↦ (toBase x).bind fun y ↦ baseCase (Ch := Ch) (t := t) (Enc_C_flatₗ Enc_C) S y)
      baseObservation (fun _ _ ↦ ())).run x y wit =
    (scriptExecution (baseCase (Ch := Ch) (t := t) (Enc_C_flatₗ Enc_C) S) baseObservation
      (fun _ _ ↦ ())).run x y (wit.1, interpretRandomness wit.2) := by
  simp only [scriptExecution]
  rw [scriptRun_done_bind, scriptRun_toBase, pure_bind]
  rfl

/-- **Zero knowledge of the last reduction of ZOOK.** On a true claim and a fresh input word, the
simulated view of `baseSimulator` has the distribution of the observed honest run of `toBase`
followed by the base case. The simulator makes `t` uniform queries to the input word. -/
theorem toBase_bind_baseCase_hvzk [SampleableType (Fin ((K + 1) * p dₘ dₛ + 2 ^ K * r) → R)]
    {S' O : Type} {td : ℕ}
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (S : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) (D : UniformQuery Unit Unit Unit td S' O)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (h_x : ⟪S x.2 0, f⟫ = x.1) :
    HVZKOn (scriptExecution
        (p := baseProtocolSpec R M (BHypercube K → «Σ») ι Ch (2 ^ K * ℓ + 2 ^ K * a)
          (2 ^ K * (p dₘ dₛ + r)) t)
        (fun x ↦ (toBase x).bind fun y ↦ baseCase (Ch := Ch) (t := t) (Enc_C_flatₗ Enc_C) S y)
        baseObservation (fun _ _ ↦ ())) D (baseSimulator (Ch := Ch) (Enc_C_flatₗ Enc_C) S D) id x
      (freshInput (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) f) 0 := by
  refine HVZKOn.of_forall fun yw h_yw ↦ ?_
  simp only [freshInput, bind_pure_comp, support_map, Set.mem_image] at h_yw
  obtain ⟨rnd, -, rfl⟩ := h_yw
  have h := baseCase_hvzk (Ch := Ch) (t := t) (Enc_C_flatₗ Enc_C) S D x.1 x.2
    (Enc_C_flat' Enc_C f rnd) f (interpretRandomness rnd) ⟨rfl, h_x⟩
  unfold HVZKOn at h ⊢
  rw [pure_bind, pure_bind] at h ⊢
  refine le_of_eq_of_le (congrArg (fun z ↦ discreteTVDist z _) ?_) h
  simp only [Execution.extView]
  rw [toBase_bind_baseCase_run]
  rfl

end Tail

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ d w td : ℕ} {S O : Type}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}
  [SampleableType Ch] [SampleableType R] [∀ i, SampleableType (ι i)]
  [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
  [∀ i, SampleableType (Rows R (K i) (r i))]

/-- The verifier's view of stage `i` of ZOOK. -/
abbrev ZookStageView {R : Type} (M : Type) (Ch : Set R) (ι Dood Dze : ℕ → Type)
    (K tood t : ℕ → ℕ) (d w : ℕ) (i : ℕ) : Type :=
  CompView (SumcheckView M Ch (K i) d) (ι i) (BHypercube (K i) → Fin w → M)
    (SwitchView M (Dood i) (Dze i) (tood i)) (t i)

/-- What the verifier sees of ZOOK: its view of each stage and of the base case, and its queries
to the input word. -/
def zookObservation
    (N : ℕ) (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ (d + 2)) (r i) →ₗ[Rᵐᵒᵖ]
      (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ (d + 2) + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ (d + 2) + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    Observation (M × St₀) (ι 0) (BHypercube (K 0) → Fin w → M)
      (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ (d + 2) w t tood N)
      (LoopView ι (fun i ↦ BHypercube (K i) → Fin w → M)
        (ZookStageView M Ch ι Dood Dze K tood t d w) (fun _ ↦ 0) N
        (BaseView R M (BHypercube (K N) → Fin w → M) Ch (2 ^ K N * ℓ N + 2 ^ K N * a N)
          (2 ^ K N * (p dₘ (d + 2) + r N)) (t N)) (t N))
      (loopQueries (fun _ ↦ 0) N (t N)) Unit Unit :=
  loopObservation
    (X := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (A := fun i ↦ BHypercube (K i) → Fin w → M)
    (Msg := fun i ↦ Fin (2 ^ K i * ℓ i + 2 ^ K i * a i) → R)
    (Rn := fun i ↦ Fin ((K i + 1) * p dₘ (d + 2) + 2 ^ K i * r i) → R)
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) (d + 2) (t i) (tood i))
    (fun i ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_dim i)
      (zeood i) (ze i))
    (fun _ ↦ stageObservation) N
    (baseObservation (R := R) (M := M) («Σ» := BHypercube (K N) → Fin w → M) (Ch := Ch)
      (ℓ := 2 ^ K N * ℓ N + 2 ^ K N * a N) (r := 2 ^ K N * (p dₘ (d + 2) + r N)) (t := t N))

/-- The error of the simulator of ZOOK: the sum over the stages `i < N` of
`2^{K_i} ζ_i + 2^{K_{i+1}} ζ_{i+1} + ζ_{ze,i}`. -/
def zookZKError (K : ℕ → ℕ) (ζ ζze : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i))

/-- The simulator of ZOOK: the simulator of each stage for the distinguisher that runs the simulator
of what follows, down to the simulator of the base case. -/
def zookSimulator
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
    (simze : ∀ i, ProbComp (Dood i × (Fin (tood i) → M)))
    (D : UniformQuery Unit Unit Unit td S O) :=
  loopSimulator (nq := t) (b := fun _ ↦ 0)
    (X := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (A := fun i ↦ BHypercube (K i) → Fin w → M)
    (V := ZookStageView M Ch ι Dood Dze K tood t d w)
    (fun i S' O'
        (D' : UniformQuery (M × StageState M (zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) R
          Ch (ι i) (Dood i) (Dze i) (K i) dₘ (t i) (tood i) w) (ι (i + 1))
          (BHypercube (K (i + 1)) → Fin w → M) (t (i + 1)) S' O') ↦
      stageSimulator (Ch := Ch) (d := d) (ι := ι i) (Dood := Dood i) (Dze := Dze i) m
        (fun (x : M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) ε γ ↦
          baseRounds (K i) (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns (ze i) (simze i) (rowsSim (k := K (i + 1)) (simC (i + 1)))
        D')
    (fun _ ↦ Fin.elim0) N id
    (baseSimulator (Ch := Ch) (Enc_C_flatₗ (Enc N))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) D)

/-- **Zero knowledge of ZOOK.** Let `m` generate `M` and let the challenges be central. For every
stage `i < N`, let the batching zero-evader be central, let `Enc i` be zero-knowledge with `p` spare
coordinates and error `ζ i`, and let the out-of-domain zero-evader be private with error `ζze i`.
Let the interleaved encoding of the last code, under a uniform mask and uniform seeds, be
zero-knowledge with error `2^{K_N} ζ_N`; it is so when `Enc N` is zero-knowledge with `p` spare
coordinates and error `ζ_N` (`IsZKEncoding.masked`).

Then on every true claim with the randomness of the input word drawn fresh, the simulated view of
`zookSimulator` is at distance at most `∑ᵢ (2^{Kᵢ} ζᵢ + 2^{Kᵢ₊₁} ζᵢ₊₁ + ζzeᵢ)` from the observed
honest run of the script `zook`. The simulator makes `t 0` uniform queries to the input word. The
script has no output word, so the distinguisher sees nothing that the verifier does not. -/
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
      (scriptExecution (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)
        (zookObservation N m Enc h_dim zeood ze S₀) (fun _ _ ↦ ()))
      D (zookSimulator N m Enc h_dim zeood ze S₀ simC simze D)
      (loopSel (nq := t) (b := fun _ ↦ 0) (fun _ ↦ Fin.elim0) N id) x
      (freshInput (Function.uncurry (Enc_C_flat' (k := K 0) (Enc 0))) f)
      (zookZKError K ζ ζze N) := by
  have h_central : ∀ (c : Ch) (y : R), (c : R) * y = y * c := fun c y ↦ (h_Ch c y).eq
  have h_next : ∀ i < N, IsZKEncoding (maskedEnc (k := K (i + 1)) (Enc (i + 1))) (t (i + 1))
      (rowsSim (k := K (i + 1)) (simC (i + 1))) (2 ^ K (i + 1) * ζ (i + 1)) := by
    intro i h_i
    rcases Nat.lt_or_ge (i + 1) N with h | h
    · exact (h_zk (i + 1) h).masked
    · obtain rfl : N = i + 1 := by omega
      exact h_zk_base
  have h := repeatUp_hvzk (nq := t) (b := fun _ ↦ 0)
    (X := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (A := fun i ↦ BHypercube (K i) → Fin w → M)
    (V := ZookStageView M Ch ι Dood Dze K tood t d w)
    (Msg := fun i ↦ Fin (2 ^ K i * ℓ i + 2 ^ K i * a i) → R)
    (Rn := fun i ↦ Fin ((K i + 1) * p dₘ (d + 2) + 2 ^ K i * r i) → R)
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) (d + 2) (t i) (tood i))
    (fun i ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_dim i)
      (zeood i) (ze i))
    (fun _ ↦ stageObservation)
    (fun i ↦ Function.uncurry (Enc_C_flat' (k := K i) (Enc i)))
    (fun i x f ↦ ⟪zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i x.2 0, f⟫ = x.1)
    (fun i ↦ stagePreVec (Ch := Ch) m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (h_dim i) (zeood i) (ze i))
    (fun i S' O'
        (D' : UniformQuery (M × StageState M (zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) R
          Ch (ι i) (Dood i) (Dze i) (K i) dₘ (t i) (tood i) w) (ι (i + 1))
          (BHypercube (K (i + 1)) → Fin w → M) (t (i + 1)) S' O') ↦
      stageSimulator (Ch := Ch) (d := d) (ι := ι i) (Dood := Dood i) (Dze := Dze i) m
        (fun (x : M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i) ε γ ↦
          baseRounds (K i) (x.1 <• (ε : R)) fun j ↦ (γ j : R))
        (sumcheckStmt m) sumcheckAns (ze i) (simze i) (rowsSim (k := K (i + 1)) (simC (i + 1)))
        D')
    (fun _ ↦ Fin.elim0)
    (fun i ↦ 2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i)) (fun _ _ ↦ ()) D N
    (fun x ↦ (toBase x).bind fun y ↦ baseCase (Ch := Ch) (t := t N) (Enc_C_flatₗ (Enc N))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    (baseObservation (R := R) (M := M) («Σ» := BHypercube (K N) → Fin w → M) (Ch := Ch)
      (ℓ := 2 ^ K N * ℓ N + 2 ^ K N * a N) (r := 2 ^ K N * (p dₘ (d + 2) + r N)) (t := t N)) 0
    (baseSimulator (Ch := Ch) (Enc_C_flatₗ (Enc N))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) D) id
    (fun i h_i S' O' D' x f h_v ↦ stage_hvzk (Ch := Ch) m (Enc i) h_m h_Ch h_d (h_zk i h_i)
      (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1)) (h_dim i)
      (zeood i) (ze i) (h_ze i h_i) (h_next i h_i) D' x f
      (by rw [slsla_leftForm_rightForm]; exact h_v))
    (fun i _ x y wit ↦ stage_run_evalDistEq_fresh m _ _ (Enc (i + 1)) (h_dim i) (zeood i) (ze i)
      x y wit)
    (fun i h_i x f h_v rnd out h_out ↦ stagePreVec_valid h_central h_d (Enc i) _ _ m (h_dim i)
      (zeood i) (ze i) (h_central_ze i h_i) x f rnd
      (by rw [slsla_leftForm_rightForm]; exact h_v) out h_out)
    (fun i _ x y tr ↦ evalClaim_stage_snd m _ _ (Enc (i + 1)) (h_dim i) (zeood i) (ze i) x y tr)
    (fun x f h_v ↦ toBase_bind_baseCase_hvzk (Enc N) _ D x f h_v) x f h_x
  have h_err : zookZKError K ζ ζze N =
      loopError (fun i ↦ 2 ^ K i * ζ i + (2 ^ K (i + 1) * ζ (i + 1) + ζze i)) N 0 := by
    rw [loopError_eq_sum, add_zero]
    rfl
  rw [h_err]
  exact h

end Protocol

end Zook
