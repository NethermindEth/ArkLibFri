/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.MaskTranscript

/-! # ZOOK: the transcripts of the mask polynomial

The sumcheck transcript of the mask polynomial over all rounds, for the zero-knowledge proofs. A
transcript is consistent when each round polynomial sums to the claim before its round. The
transcript of a mask is consistent, every consistent transcript is the transcript of some mask when
`m` generates `M`, and the transcript is additive in the mask. The first part works with the
columns of `MaskSumcheck.lean`, the second with masks.

## Main statements

* `consistent_maskRounds`: the transcript is consistent.
* `exists_maskRounds_eq`: every consistent transcript is the transcript of some columns.
* `maskRounds_add`: the transcript is additive in the columns.
* `exists_mask_of_consistent`: if `m` generates `M`, every consistent transcript is the transcript
  of some mask.

## Correspondence with [CFW26]

* `Consistent`: the set `T_γ` of Lemma 6.2.
* `consistent_maskRounds`, `eval_maskRoundPoly_maskCols`: Lemma 6.2.
* `exists_maskRounds_eq`: Lemma 6.2, item 2, on columns.
* `exists_mask_of_consistent`: Lemma 6.2, item 2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

section Columns

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {d k : ℕ}

/-- The round polynomials of the mask polynomial, from its columns. After each round the first
variable is fixed to the challenge. -/
def maskRounds : (k : ℕ) → (Fin (d + 1) → Fin (k + 1) → M) → (Fin d → R) → (Fin k → R) →
    Fin k → UniPoly M (d + 2)
  | 0, _, _, _ => Fin.elim0
  | k + 1, A, g, γ => Fin.cons (maskRoundPoly k A g)
      (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ))

/-- A consistent sumcheck transcript: the values of each round polynomial at `0` and `1` add up to
the claim before the round, which is `μ` for the first round and the value of the previous round
polynomial at its challenge afterwards. -/
def Consistent {D : ℕ} : (k : ℕ) → (Fin k → R) → M → (Fin k → UniPoly M D) → Prop
  | 0, _, _, _ => True
  | k + 1, γ, μ, h => UniPoly.eval (h 0) (0 : R) + UniPoly.eval (h 0) (1 : R) = μ ∧
      Consistent k (Fin.tail γ) (UniPoly.eval (h 0) (γ 0)) (Fin.tail h)

/-- The sumcheck transcript of the mask polynomial is consistent. -/
theorem consistent_maskRounds : ∀ (k : ℕ) (A : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R)
    (γ : Fin k → R), (∀ i y, Commute (γ i) y) →
    Consistent k γ (maskTotal k A g) (maskRounds k A g γ)
  | 0, _, _, _, _ => trivial
  | k + 1, A, g, γ, h_γ => by
    refine ⟨?_, ?_⟩
    · change UniPoly.eval (maskRoundPoly k A g) (0 : R) +
        UniPoly.eval (maskRoundPoly k A g) (1 : R) = _
      rw [eval_maskRoundPoly A g 0 (Commute.zero_left), eval_maskRoundPoly A g 1 (Commute.one_left),
        maskTotal_succ]
    · change Consistent k (Fin.tail γ) (UniPoly.eval (maskRoundPoly k A g) (γ 0))
        (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ))
      rw [eval_maskRoundPoly A g (γ 0) (h_γ 0)]
      exact consistent_maskRounds k _ _ _ fun i ↦ h_γ i.succ

theorem maskSum_sub (k : ℕ) (a a' : Fin (k + 1) → M) :
    maskSum k (a - a') = maskSum k a - maskSum k a' :=
  eq_sub_of_add_eq (by rw [← maskSum_add, sub_add_cancel])

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem snoc_zero_succ [Zero M] {n : ℕ} (v : Fin (n + 1) → M) (j : Fin (n + 1)) :
    (Fin.snoc v 0 : Fin (n + 2) → M) j.succ = (Fin.snoc (Fin.tail v) 0 : Fin (n + 1) → M) j := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-- The leading coefficients of the columns can be chosen so that the round polynomial has
prescribed coefficients above the linear one: the system is triangular. -/
theorem exists_leading (γ : R) : ∀ (n : ℕ) (t s : Fin n → M), ∃ c : Fin n → M, ∀ e : Fin n,
    c e + ((Fin.snoc s 0 : Fin (n + 1) → M) e.succ -
      (Fin.snoc c 0 : Fin (n + 1) → M) e.succ <• γ) = t e
  | 0, _, _ => ⟨Fin.elim0, fun e ↦ e.elim0⟩
  | n + 1, t, s => by
    obtain ⟨c', h_c'⟩ := exists_leading γ n (Fin.tail t) (Fin.tail s)
    refine ⟨Fin.cons (t 0 - ((Fin.snoc s 0 : Fin (n + 2) → M) 1 -
      (Fin.snoc c' 0 : Fin (n + 1) → M) 0 <• γ)) c', fun e ↦ ?_⟩
    refine Fin.cases ?_ (fun e' ↦ ?_) e
    · rw [← Fin.succ_zero_eq_one]
      simp only [Fin.cons_zero, snoc_zero_succ, Fin.tail_cons]
      abel
    · rw [Fin.cons_succ, snoc_zero_succ, snoc_zero_succ, Fin.tail_cons]
      exact h_c' e'

/-- **Every consistent transcript is the transcript of some columns.** The challenges are central.
The proof is by induction on the number of variables. The columns after the first challenge come
from the induction hypothesis, and the leading coefficients of the columns are chosen so that the
first round polynomial is the prescribed one. -/
theorem exists_maskRounds_eq : ∀ (k : ℕ) (g : Fin d → R) (γ : Fin k → R),
    (∀ i y, Commute (γ i) y) → ∀ (μ : M) (h : Fin k → UniPoly M (d + 2)), Consistent k γ μ h →
    ∃ A : Fin (d + 1) → Fin (k + 1) → M, maskTotal k A g = μ ∧ maskRounds k A g γ = h
  | 0, g, γ, _, μ, h, _ => by
    refine ⟨Fin.cons (fun _ ↦ μ) 0, ?_, funext fun i ↦ i.elim0⟩
    simp [maskTotal, maskSum, maskWeightSum]
  | k + 1, g, γ, h_γ, μ, h, h_cons => by
    obtain ⟨h_sum, h_rest⟩ := h_cons
    obtain ⟨A', h_total, h_rounds⟩ := exists_maskRounds_eq k (nextWeights g (γ 0)) (Fin.tail γ)
      (fun i ↦ h_γ i.succ) _ _ h_rest
    obtain ⟨c, h_c⟩ := exists_leading (γ 0) d (fun e ↦ h 0 e.succ.succ)
      (fun e ↦ maskSum k (A' e.succ))
    let c₀ : M := h 0 1 - ∑ e : Fin d, (c e <• g e + k • c e) -
      (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ) - c e <• γ 0) 0 : Fin (d + 1) → M) 0
    let C : Fin (d + 1) → M := Fin.cons c₀ c
    let A : Fin (d + 1) → Fin (k + 2) → M := fun e ↦
      Fin.cons (C e) (A' e - (Pi.single 0 (C e <• γ 0) : Fin (k + 1) → M))
    have h_fix : fixCols A (γ 0) = A' := by
      funext e
      simp [fixCols, A]
    have h_S (e : Fin d) :
        maskSum k (Fin.tail (A e.succ)) = maskSum k (A' e.succ) - c e <• γ 0 := by
      simp [A, C, maskSum_sub, maskSum_single]
    have h_snoc : (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ) - c e <• γ 0) 0 :
        Fin (d + 1) → M) = fun i ↦ (Fin.snoc (fun e : Fin d ↦ maskSum k (A' e.succ)) 0 :
          Fin (d + 1) → M) i - (Fin.snoc c 0 : Fin (d + 1) → M) i <• γ 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    have h_tail : Fin.tail (maskRoundPoly k A g) = Fin.tail (h 0) := by
      funext i
      refine Fin.cases ?_ (fun e ↦ ?_) i
      · simp only [maskRoundPoly, Fin.tail_cons, Pi.add_apply, Fin.cons_zero, h_S]
        simp only [A, C, c₀, Fin.cons_zero, Fin.cons_succ, Fin.tail, Fin.succ_zero_eq_one]
        abel
      · simp only [maskRoundPoly, Fin.tail_cons, Pi.add_apply, Fin.cons_succ, h_S, h_snoc]
        simpa [A, C, Fin.tail] using h_c e
    have h_eval : UniPoly.eval (maskRoundPoly k A g) (γ 0) = UniPoly.eval (h 0) (γ 0) := by
      rw [eval_maskRoundPoly A g (γ 0) (h_γ 0), h_fix, h_total]
    have h_poly : maskRoundPoly k A g = h 0 := by
      rw [← Fin.cons_self_tail (maskRoundPoly k A g), ← Fin.cons_self_tail (h 0),
        UniPoly.eval_cons, UniPoly.eval_cons, h_tail] at h_eval
      rw [← Fin.cons_self_tail (maskRoundPoly k A g), ← Fin.cons_self_tail (h 0), h_tail,
        add_right_cancel h_eval]
    refine ⟨A, ?_, ?_⟩
    · rw [maskTotal_succ, ← eval_maskRoundPoly A g 0 Commute.zero_left,
        ← eval_maskRoundPoly A g 1 Commute.one_left, h_poly, h_sum]
    · change Fin.cons (maskRoundPoly k A g)
        (maskRounds k (fixCols A (γ 0)) (nextWeights g (γ 0)) (Fin.tail γ)) = h
      rw [h_poly, h_fix, h_rounds, Fin.cons_self_tail]

section Additive

omit [Module Rᵐᵒᵖ M] in
theorem snoc_zero_add {n : ℕ} (a b : Fin n → M) :
    (Fin.snoc (fun e ↦ a e + b e) 0 : Fin (n + 1) → M) = Fin.snoc a 0 + Fin.snoc b 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

omit [Module Rᵐᵒᵖ M] in
theorem cons_add_cons {n : ℕ} {N : Type} [Add N] (a b : N) (v w : Fin n → N) :
    (Fin.cons (a + b) (v + w) : Fin (n + 1) → N) = Fin.cons a v + Fin.cons b w := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

theorem fixCols_add (A A' : Fin (d + 1) → Fin (k + 2) → M) (x : R) :
    fixCols (A + A') x = fixCols A x + fixCols A' x := by
  funext e i
  have h : Fin.tail (A e + A' e) = Fin.tail (A e) + Fin.tail (A' e) := rfl
  simp only [fixCols, Pi.add_apply, h, smul_add, Pi.single_add]
  abel

/-- The total of the mask polynomial is additive in the columns. -/
theorem maskTotal_add (A A' : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R) :
    maskTotal k (A + A') g = maskTotal k A g + maskTotal k A' g := by
  simp only [maskTotal, Pi.add_apply, maskSum_add, maskWeightSum_add, smul_add,
    Finset.sum_add_distrib]
  abel

/-- The round polynomial of the mask polynomial is additive in the columns. -/
theorem maskRoundPoly_add (A A' : Fin (d + 1) → Fin (k + 2) → M) (g : Fin d → R) :
    maskRoundPoly k (A + A') g = maskRoundPoly k A g + maskRoundPoly k A' g := by
  have h (a a' : Fin (k + 2) → M) : Fin.tail (a + a') = Fin.tail a + Fin.tail a' := rfl
  funext τ
  induction τ using Fin.cases with
  | zero =>
    simp only [maskRoundPoly, Fin.cons_zero, Pi.add_apply, h, maskSum_add, maskWeightSum_add,
      smul_add, Finset.sum_add_distrib]
    abel
  | succ τ =>
    simp only [maskRoundPoly, Fin.cons_succ, Pi.add_apply, h, maskSum_add, snoc_zero_add]
    induction τ using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, smul_add, Finset.sum_add_distrib]
      abel
    | succ τ =>
      simp only [Fin.cons_succ]
      abel

/-- The round polynomials of the mask polynomial are additive in the columns. -/
theorem maskRounds_add : ∀ (k : ℕ) (A A' : Fin (d + 1) → Fin (k + 1) → M) (g : Fin d → R)
    (γ : Fin k → R), maskRounds k (A + A') g γ = maskRounds k A g γ + maskRounds k A' g γ
  | 0, _, _, _, _ => funext fun i ↦ i.elim0
  | k + 1, A, A', g, γ => by
    simp only [maskRounds, maskRoundPoly_add, fixCols_add, maskRounds_add k, cons_add_cons]

end Additive

end Columns

section Masks

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {k dₘ dₛ d : ℕ}

theorem maskCols_add (m : Fin dₘ → M) (σ σ' : Mask R k dₘ (d + 2)) :
    maskCols m (σ + σ') = maskCols m σ + maskCols m σ' := by
  funext e i
  simp [maskCols, add_smul, Finset.sum_add_distrib]

/-- If `m` generates `M`, every family of columns is the family of columns of a mask. -/
theorem maskCols_surjective {m : Fin dₘ → M}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ) :
    Function.Surjective (maskCols (R := R) (k := k) (d := d) m) := by
  intro A
  choose c h_c using fun (e : Fin (d + 1)) (i : Fin (k + 1)) ↦ h_m (A e i)
  refine ⟨fun i ue ↦ c (finProdFinEquiv.symm ue).2 i (finProdFinEquiv.symm ue).1, ?_⟩
  funext e i
  simp [maskCols, h_c]

/-- **The round polynomial of the mask polynomial**: at a central `x`, the round polynomial computed
from the columns is the sum of the mask polynomial over the hypercube, with its first variable fixed
to `x`. -/
theorem eval_maskRoundPoly_maskCols (m : Fin dₘ → M) (σ : Mask R (k + 1) dₘ (d + 2))
    (g : Fin d → R) (x : R) (h_x : ∀ y, Commute x y) :
    UniPoly.eval (maskRoundPoly k (maskCols m σ) g) x =
      ∑ b : BHypercube k, maskPolyAt σ m g (Fin.cons x (b : Fin k → R) : Fin (k + 1) → R) := by
  rw [eval_maskRoundPoly _ _ _ h_x, ← maskCols_maskFix, ← sum_maskPolyAt]
  exact Finset.sum_congr rfl fun b _ ↦ (maskPolyAt_cons σ m g x _).symm

/-- **Every consistent transcript is the transcript of a mask.** If `m` generates `M` and the
challenges are central, the map from masks to sumcheck transcripts of the mask polynomial is onto
the consistent transcripts. -/
theorem exists_mask_of_consistent {m : Fin dₘ → M}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ) (g : Fin d → R) (γ : Fin k → R)
    (h_γ : ∀ i y, Commute (γ i) y) (μ : M) (h : Fin k → UniPoly M (d + 2))
    (h_cons : Consistent k γ μ h) :
    ∃ σ : Mask R k dₘ (d + 2),
      maskTotal k (maskCols m σ) g = μ ∧ maskRounds k (maskCols m σ) g γ = h := by
  obtain ⟨A, h_A⟩ := exists_maskRounds_eq k g γ h_γ μ h h_cons
  obtain ⟨σ, rfl⟩ := maskCols_surjective (k := k) (d := d) h_m A
  exact ⟨σ, h_A⟩

end Masks

end Zook

end Whir
