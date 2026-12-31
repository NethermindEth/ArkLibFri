/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Honest
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Stage

/-! # ZOOK: the closed form of the honest run of a stage

`stagePre` is a probabilistic computation that restates the honest run of the script `stage` up to
the randomness of the next encoding: the sumcheck with the transcript of the honest prover, then
the code switch on its output. The round polynomials are `honestRounds`, the output witness is the
folded state `foldAll`, and the output oracle is the fold of the input oracle. `stagePre_valid` is
completeness of this run: it maps a true claim to a true claim.

`stagePre` is not derived from the script. `stage_run_evalDistEq` in
`ZeroKnowledge/ScriptStage.lean` shows that the observed run of the script has its distribution,
and the zero-knowledge theorem `zook_hvzk` of `ZeroKnowledge/ScriptProtocol.lean` is stated for
the script. The witness of `stagePre` holds the randomness as a mask and the seeds of the rows,
and the witness of a script holds it as one vector; `maskSeed` is the bijection.

## Correspondence with [CFW26]

* `sumcheckClaim`: the tuple `u` in the proof of Lemma 6.5.
* `sumcheck_exact`: Construction 6.4.
* `stagePre`, `stagePre_valid`: Theorem 9.12.
* `IsZKEncoding.masked`: Claims 3.24 and 3.26.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open OracleComp
open scoped RightActions

section Stage

variable {R M ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a r dₘ d w : ℕ} {Ch : Set R}

/-- The round polynomials of the claim on the message: those of the honest prover with the mask
`0`. -/
def sumcheckClaim (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (ε : Ch) (γ : Fin K → Ch) :
    Fin K → UniPoly M (d + 2) :=
  honestRounds m sl slₐ x.2 ε K (Fin.elim0 : Fin 0 → Ch)
    (⟨K, f, 0, 0⟩ : FoldedWitness R ℓ a dₘ (d + 2) 0) γ

/-- The output statement of the sumcheck, from the view of the verifier: the claim after the
rounds, and the states of the fixed form and of the mask form. -/
def sumcheckStmt (m : Fin dₘ → M) (x : M × St) (v : SumcheckView M Ch K d) :
    M × SumcheckState M St R Ch K dₘ :=
  (finalClaim K (v.1 + x.1 <• (v.2.1 : R)) (fun i ↦ (v.2.2.1 i : R)) v.2.2.2,
    ((x.2, v.2.2.1), v.2.1), (fun i ↦ (v.2.2.1 i : R), m))

/-- The output witness of the honest sumcheck prover: its folded state, as a message of `C^{+p}`
with its seed. -/
def sumcheckWit
    (w : (Fin (2 ^ K * ℓ + 2 ^ K * a) → R) × (Mask R K dₘ (d + 2) × Rows R K r))
    (v : SumcheckView M Ch K d) : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) :=
  plusWitness (foldAll K (⟨K, w.1, w.2.1, w.2.2⟩ : FoldedWitness R ℓ a dₘ (d + 2) r) v.2.2.1)

/-- A symbol of the output oracle of the sumcheck: the fold of a column of the input oracle. -/
def sumcheckAns (x' : M × SumcheckState M St R Ch K dₘ) (col : BHypercube K → Fin w → M) :
    Fin w → M :=
  ∑ b : BHypercube K, col b <• eq (b : Fin K → R) x'.2.2.1

/-- The columns `0` have total `0`. -/
theorem maskTotal_zero (g : Fin d → R) :
    maskTotal K (0 : Fin (d + 1) → Fin (K + 1) → M) g = 0 := by
  simp [maskTotal, maskSum_zero, maskWeightSum_zero]

/-- The transcript of the honest sumcheck prover is the transcript of the mask polynomial plus
the round polynomials of the claim on the message. -/
theorem maskRounds_add_sumcheckClaim (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St))
    (slₐ : ⟨M{2 ^ K * a}|(St)) (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (σ : Mask R K dₘ (d + 2)) (seed : Rows R K r) (ε : Ch) (γ : Fin K → Ch) :
    maskRounds K (maskCols m σ) (0 : Fin d → R) (fun i ↦ (γ i : R)) +
        sumcheckClaim m sl slₐ x f ε γ =
      honestRounds m sl slₐ x.2 ε K (Fin.elim0 : Fin 0 → Ch)
        (⟨K, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ (d + 2) r) γ := by
  have h_pre : (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = (Fin.elim0 : Fin 0 → R) :=
    funext fun i ↦ i.elim0
  rw [honestRounds_eq_maskRounds_add m sl slₐ x.2 ε K 0 (Nat.zero_add K).symm Fin.elim0 f σ seed
    (0 : Rows R K 0) γ, h_pre, roundWeights_elim0]
  rfl

/-- A symbol of the output oracle of the sumcheck is the symbol of the folded word. -/
theorem sumcheckAns_eq_fold (x' : M × SumcheckState M St R Ch K dₘ)
    (y : InterleavedWord ι (Fin w → M) (K + 0)) (z : ι) :
    sumcheckAns x' (y z) = fold K y x'.2.2.1 z Fin.elim0 := by
  have h_b (b : BHypercube K) : (Fin.append b Fin.elim0 : Fin (K + 0) → Fin 2) = b :=
    Fin.append_elim0 b
  simp only [sumcheckAns, fold, h_b]

/-- **Completeness of the honest sumcheck.** On a true claim, the output statement, the fold of the
input oracle and the folded state of the honest prover are in the exact relation of `C^{+p}` for the
form `sl_sc`. -/
theorem sumcheck_exact
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (σ : Mask R K dₘ (d + 2))
    (seed : Rows R K r) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) (ε : Ch) (γ : Fin K → Ch) :
    ((sumcheckStmt m x (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ)),
        fun z ↦ sumcheckAns (sumcheckStmt m x (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ)))
          (maskedEnc Enc_C (f, (σ, seed)) z)),
      sumcheckWit (f, (σ, seed)) (maskView m σ ε γ (sumcheckClaim m sl slₐ x f ε γ))) ∈
      exactRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) := by
  obtain ⟨μ, st⟩ := x
  have h_zero := roundRelation_zero (Ch := Ch) (by omega : 3 ≤ d + 2) Enc_C sl slₐ m μ st f σ
    seed h_x ε
  obtain ⟨-, h_fin⟩ := roundRelation_honestRounds h_central (by omega) Enc_C sl slₐ m st ε _ K 0
    (Nat.zero_add K).symm Fin.elim0 _ _ γ h_zero
  rw [append_elim0_cast] at h_fin
  have h_out := outputRelation_exact h_central Enc_C sl slₐ m _ _ _
    (roundRelation_output Enc_C sl slₐ m _ st ε γ _ _ h_fin)
  have h_or (S : M × SumcheckState M St R Ch K dₘ) (h_S : S.2.2.1 = fun i ↦ (γ i : R)) :
      (fun z ↦ sumcheckAns S (maskedEnc Enc_C (f, (σ, seed)) z)) =
        fun z ↦ fold K (Enc_C_flat Enc_C f (flatRand σ seed)) (fun i ↦ (γ i : R)) z Fin.elim0 := by
    funext z
    rw [← h_S]
    exact sumcheckAns_eq_fold S _ z
  rw [h_or _ rfl]
  simp only [sumcheckStmt, maskView, sumcheckWit]
  rw [maskRounds_add_sumcheckClaim m sl slₐ (μ, st) f σ seed ε γ, ← sum_U]
  exact h_out

/-- The round polynomials of the claim on the message are consistent with the claim times `ε`. -/
theorem sumcheckClaim_consistent
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1)
    (ε : Ch) (γ : Fin K → Ch) :
    Consistent K (fun i ↦ (γ i : R)) (x.1 <• (ε : R))
      (sumcheckClaim (d := d) m sl slₐ x f ε γ) := by
  let E₀ : MessageWithRandomness R ℓ a (p dₘ (d + 2)) 0 →ₗ[Rᵐᵒᵖ] (Unit → M) := 0
  have h_zero := roundRelation_zero (Ch := Ch) (by omega : 3 ≤ d + 2) E₀ sl slₐ m x.1 x.2 f 0 0
    h_x ε
  have h := (roundRelation_honestRounds h_central (by omega) E₀ sl slₐ m x.2 ε _ K 0
    (Nat.zero_add K).symm Fin.elim0 _ _ γ h_zero).1
  rwa [sum_U, maskCols_zero, maskTotal_zero, zero_add] at h

end Stage

section StagePre

variable {R M ι St Dood Dze N : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {K ℓ a r dₘ d w rood t tood : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType R] [SampleableType ι] [SampleableType Dood]
  [SampleableType Dze]

/-- The honest execution of a stage of ZOOK up to the randomness of the next encoding: the sumcheck
with the transcript of the honest prover, then the code switch on its output. -/
def stagePre (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (toMsg : (Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → BHypercube K → Fin w → M)
    (wit : (Fin (2 ^ K * ℓ + 2 ^ K * a) → R) × (Mask R K dₘ (d + 2) × Rows R K r)) :
    ProbComp (CompView (SumcheckView M Ch K d) ι (BHypercube K → Fin w → M)
        (SwitchView M Dood Dze tood) t × (Fin 0 → ι) ×
      (M × StageState M St R Ch ι Dood Dze K dₘ t tood w) × N) := do
  let e₁ ← (sumcheckExecution m (sumcheckClaim m sl slₐ) (sumcheckStmt m) (fun _ ↦ sumcheckWit)
    sumcheckAns).run x y wit
  let a ← switchPre toMsg zeood ze e₁.stmt (fun q ↦ sumcheckAns e₁.stmt (e₁.under q)) e₁.wit
  pure ((e₁.view, (a.2.1, fun i ↦ e₁.under (a.2.1 i)), a.1), e₁.queries, a.2.2.1, a.2.2.2)

/-- A stage with the transcript of the honest prover has fresh output. -/
theorem stageExecution_eq_fresh_stagePre {ι' «Σ'» Rn : Type} [SampleableType Rn]
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (enc : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    stageExecution (ι := ι) (Ch := Ch) (r := r) m (sumcheckClaim m sl slₐ) (sumcheckStmt m)
        (fun _ ↦ sumcheckWit) sumcheckAns enc toMsg zeood ze =
      Execution.fresh (stagePre m sl slₐ toMsg zeood ze) enc :=
  Execution.comp_fresh _ _ _

/-- **Completeness of a stage.** On a true claim, the honest execution of a stage outputs a true
claim: the output form at the output message is the output claim. -/
theorem stagePre_valid
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c) (h_d : 1 ≤ d)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    {n' : ℕ} (h_dim : ℓ + a + p dₘ (d + 2) + r + rood = n')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ (d + 2) + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (x : M × St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R)
    (rnd : Mask R K dₘ (d + 2) × Rows R K r) (h_x : ⟪slsla sl slₐ x.2 0, f⟫ = x.1) :
    ∀ out ∈ support (stagePre (Ch := Ch) m sl slₐ
        (fun (G : Fin (ℓ + a + p dₘ (d + 2) + r + rood) → R) (i : Fin n') ↦
          G (Fin.cast h_dim.symm i)) zeood ze x (maskedEnc Enc_C (f, rnd)) (f, rnd)),
      ⟪castForm h_dim.symm (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)
        out.2.2.1.2 0, out.2.2.2⟫ = out.2.2.1.1 := by
  intro out h_out
  obtain ⟨σ, seed⟩ := rnd
  simp only [stagePre, sumcheckExecution, switchPre, bind_assoc, pure_bind, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at h_out
  obtain ⟨ε, -, γ, -, ood, -, ρood, -, Q, -, ρ, -, rfl⟩ := h_out
  obtain ⟨h_y, h_claim⟩ := sumcheck_exact h_central h_d Enc_C sl slₐ m x f σ seed h_x ε γ
  dsimp only at h_y h_claim ⊢
  rw [innerProd_castForm h_dim,
    honest_codeSwitch (plusEnc Enc_C) (sumcheckForm m sl slₐ) zeood ze h_central_ze, h_claim,
    ← h_y]

end StagePre

section Masked

variable {R «Σ» ι : Type} [Ring R] {k ℓ a dₘ d r t : ℕ}
  [SampleableType R] [SampleableType ι] [SampleableType (Rows R k r)]

/-- If `Enc_C` is zero-knowledge with `p` spare coordinates and error `ζ`, the encoding of the input
oracle of the sumcheck is zero-knowledge with error `2^k ζ`. -/
theorem IsZKEncoding.masked {Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r → ι → «Σ»}
    {sim : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t sim ζ) :
    IsZKEncoding (maskedEnc (k := k) Enc_C) t (rowsSim sim) (2 ^ k * ζ) :=
  ((h.rows (k := k)).comp_message
    fun x : (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × Mask R k dₘ (d + 2) ↦
      (x.1, fun b ↦ s_b x.2 b)).comap (Equiv.refl _)

end Masked

end Zook
