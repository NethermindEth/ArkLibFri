/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Soundness

/-! # WHIR: perfect completeness -/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp Polynomial MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` after `k` sumcheck rounds. -/
def roundRelation
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : ℕ) :
    Set
      ((SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) ×
        WitnessPreSumcheck F num_vars) :=
  { x | ∃ h : k ≤ num_vars,
    IsHonest domain ⟨k, Nat.lt_succ_of_le h⟩ x.1.1.1 x.1.1.1.target x.1.1.2 x.1.2 x.2.f_hat }

omit [DecidableEq F] in
/-- The word is the encoding of `f̂` and `∑_b ŵ(f̂(b), b) = σ`. -/
def relation
    (domain : Domain.SmoothCosetFftDomain log_order F) :
    Set
      ((Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) ×
        WitnessPreSumcheck F num_vars) :=
  { x | x.1.2 = encode domain x.2.f_hat ∧
    ReedSolomon.weightConstraint x.2.f_hat.val x.1.1.weightPolynomial.val x.1.1.target }

section Honest

omit [DecidableEq F] in
/-- `∑_b ŵ(f̂(α, b), α, b)`, the sum in the weight constraint after the rounds `α`, is the
sumcheck sum of `ŵ(f̂(X), X)` over the hypercube with the prefix `α`. -/
theorem sum_eval_foldWeight_fixPrefix
    (k : Fin (num_vars + 1))
    (weight : WeightPolynomial F num_vars degZ degX)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (α : Fin k → F) :
    ∑ b : Fin (num_vars - k) → Fin 2,
        eval (ReedSolomon.toWeightAssignment (fixPrefix _ k f_hat α).val b)
          (Utils.foldWeight weight.val α) =
      ∑ x ∈ (Finset.univ.map (booleanDomain F)) ^ᶠ (num_vars - k),
        eval (Fin.append α x ∘ Fin.cast (by omega))
          (Witness.composePolynomials f_hat weight).val := by
  classical
  rw [Finset.map_eq_image, Fintype.piFinset_image, Fintype.piFinset_univ,
    Finset.sum_image fun b _ b' _ h ↦ funext fun i ↦ (booleanDomain F).injective (congrFun h i)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Utils.foldWeight, eval_eval₂_C, Witness.composePolynomials, eval_eval₂_C]
  refine congrArg (fun x ↦ eval x weight.val) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.cases_zero, MvPolynomial.eval_X]
    exact eval_fixFirstVariablesOfMQP_append _ _ _ _
  · simp only [Fin.cases_succ, MvPolynomial.eval_X]
    split_ifs with h_i
    · simp [Fin.append, Fin.addCases, h_i]
      rfl
    · simp [Fin.append, Fin.addCases, h_i, ReedSolomon.toWeightAssignment, booleanDomain,
        Fin.subNat]

omit [DecidableEq F] in
/-- The honest round polynomial passes the sumcheck check and keeps the relation. -/
theorem honest_sumcheckRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain j) :
    letI h :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    h.val.eval 0 + h.val.eval 1 = statement.target ∧
    ∀ a, ((({ statement with target := h.val.eval a }, Fin.snoc α a), f), w) ∈
      roundRelation domain (j + 1) := by
  obtain ⟨h_j, h_enc, h_w⟩ := h_rel
  let i : Fin num_vars := j.castLE (by omega)
  let p := Witness.composePolynomials w.f_hat statement.weightPolynomial
  have h_round : (((⟨statement.target, α⟩ : Sumcheck.Spec.StatementRound F num_vars i.castSucc),
      fun _ ↦ p), ()) ∈
      Sumcheck.Spec.relationRound F num_vars (degZ + degX) (booleanDomain F) i.castSucc := by
    change _ = _
    rw [← h_w]
    exact (sum_eval_foldWeight_fixPrefix ⟨j, by omega⟩ _ _ α).symm
  refine ⟨?_, fun a ↦ ⟨by omega, h_enc, ?_⟩⟩
  · have h_sum := Sumcheck.Spec.SingleRound.projected_sum_of_relationRound F num_vars
      (degZ + degX) (booleanDomain F) i _ p h_round
    rw [Finset.sum_map_toList] at h_sum
    simpa [Fin.sum_univ_two, booleanDomain] using h_sum
  · unfold ReedSolomon.weightConstraint
    rw [sum_eval_foldWeight_fixPrefix ⟨j + 1, by omega⟩]
    exact Sumcheck.Spec.SingleRound.relationRound_projected_output F num_vars (degZ + degX)
      (booleanDomain F) i ⟨statement.target, α⟩ p a

/-- The fold of the honest word is the encoding of `f̂(α, ·)` (Claim 4.15 of [ACFY24b]). -/
theorem honest_foldOracle
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k) :
    (((⟨statement.target, statement.weightPolynomial.fold α⟩ :
          Statement F (num_vars - k) degZ degX),
        ProximityGap.iteratedFoldWord domain f k α),
      (⟨fixPrefix _ k w.f_hat α⟩ : WitnessPreSumcheck F (num_vars - k))) ∈
      relation (domain.subdomain k) := by
  obtain ⟨_, h_enc, h_w⟩ := h_rel
  refine ⟨?_, h_w⟩
  change ProximityGap.iteratedFoldWord domain f k α =
    encode (domain.subdomain k) (fixPrefix _ k w.f_hat α)
  change f = encode domain w.f_hat at h_enc
  subst h_enc
  obtain ⟨_ | k, h_k⟩ := k
  · have h_α : α = Fin.elim0 := funext fun i ↦ i.elim0
    subst h_α
    have h_fix : fixPrefix num_vars ⟨0, h_k⟩ w.f_hat Fin.elim0 = w.f_hat :=
      Subtype.ext (fixFirstVariablesOfMQP_zero _ _)
    change encode domain w.f_hat = encode (domain.subdomain 0) _
    rw [h_fix, Domain.CosetFftDomain.subdomain_zero_eq_self]
  · have : ProximityGap.FoldingContext (k + 1) num_vars log_order :=
      ProximityGap.FoldingContext.mk' (by omega) (by omega) h_domain
    rw [encode, ProximityGap.iteratedFoldWord_eq_evalOnPoints_powAlgHom (g := w.f_hat) rfl, encode]
    have h_fix : (fixPrefix num_vars ⟨k + 1, h_k⟩ w.f_hat α).val =
        MvPolynomial.aeval (fun i : Fin num_vars ↦ if h : i.val < k + 1 then
          MvPolynomial.C (α ⟨i.val, h⟩) else MvPolynomial.X
            (⟨i.val - (k + 1), by have := i.isLt; omega⟩ : Fin (num_vars - (k + 1))))
          w.f_hat.val :=
      fixFirstVariablesOfMQP_eq_bind₁ _ _ _
    rw [h_fix]

omit [DecidableEq F] in
/-- The honest code switch keeps the relation. -/
theorem honest_codeSwitch
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : ((statement, f), w) ∈ relation domain)
    (z0 : F)
    (c : (Fin t → Fin (2 ^ log_order)) × F) :
    (((nextStatement domain statement.weightPolynomial statement.target z0
          ((LinearMvExtension.powAlgHom w.f_hat.val).eval z0) c.1 c.2 (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)),
      encode domain' w.f_hat), w) ∈
      roundRelation domain' 0 := by
  obtain ⟨h_enc, h_w⟩ := h_rel
  change f = encode domain w.f_hat at h_enc
  subst h_enc
  refine ⟨Nat.zero_le _, rfl, ?_⟩
  rw [show ∀ h, fixPrefix num_vars ⟨0, h⟩ w.f_hat Fin.elim0 = w.f_hat from
    fun _ ↦ Subtype.ext (fixFirstVariablesOfMQP_zero _ _)]
  erw [Utils.foldWeight_elim0]
  change ReedSolomon.weightConstraint w.f_hat.val
    (statement.weightPolynomial.val + MvPolynomial.X 0 * ∑ i : Fin (t + 1),
      MvPolynomial.C c.2 ^ (i.val + 1) *
      rename Fin.succ (eqPolynomial (powPoint num_vars
        ((Fin.cases z0 (domain ∘ c.1) : Fin (t + 1) → F) i))))
    (statement.target + c.2 * (LinearMvExtension.powAlgHom w.f_hat.val).eval z0 +
      ∑ j : Fin t, c.2 ^ (j.1 + 2) * encode domain w.f_hat (c.1 j))
  unfold ReedSolomon.weightConstraint at h_w
  rw [weightConstraint_add_iff _ w.f_hat.2, h_w, Fin.sum_univ_succ, add_assoc]
  congr 1
  simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply, Fin.val_zero, Fin.val_succ,
    zero_add, pow_one, encode, ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMvExtension.eval_powAlgHom]
  rfl

omit [DecidableEq F] in
/-- The honest final polynomial passes the final checks. -/
theorem honest_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : ((statement, f), w) ∈ relation domain)
    (rs : Fin t → Fin (2 ^ log_order)) :
    finalCheck domain statement.weightPolynomial statement.target w.f_hat rs
      (fun ℓ ↦ f (rs ℓ)) :=
  ⟨fun ℓ ↦ (congrFun h_rel.1 (rs ℓ)).symm, h_rel.2⟩

end Honest

section Rounds

/-- Perfect completeness of sumcheck round `j`. -/
theorem sumcheckRound_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k) :
    PerfectlyComplete (sumcheckRound (degZ := degZ) (degX := degX) (log_order := log_order) j)
      (roundRelation domain j) (roundRelation domain (j + 1)) := by
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  obtain ⟨h_sum, h_next⟩ := honest_sumcheckRound domain j statement α f w h_rel
  simp only [Choreo.jointRun, sumcheckRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_check, Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := h_obs
  exact ⟨by simpa using h_sum, h_next a⟩

omit [DecidableEq F] in
/-- Perfect completeness of `foldOracle`. -/
theorem foldOracle_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (foldOracle (degZ := degZ) (degX := degX) domain k h_domain)
      (roundRelation domain k) (relation (domain.subdomain k)) := by
  classical
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, foldOracle, withInputOracles, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, support_pure,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at h_obs
  subst h_obs
  refine ⟨rfl, ?_⟩
  have h := honest_foldOracle domain k h_domain statement α f w h_rel
  rwa [← foldAtPointRec_eq_iteratedFoldWord domain f α (by omega)] at h

omit [DecidableEq F] in
/-- Perfect completeness of the code switch. -/
theorem codeSwitch_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ) :
    PerfectlyComplete
      (codeSwitch (num_vars := num_vars) (degZ := degZ) (degX := degX) domain domain' t)
      (relation domain) (roundRelation domain' 0) := by
  classical
  rintro ⟨statement, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, codeSwitch, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_simulateQ_liftChalChallenge, Choreo.support_simulateQ_liftChalOracle,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨z0, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  exact ⟨rfl, honest_codeSwitch domain domain' statement f w h_rel z0 c⟩

/-- Perfect completeness of the final round. -/
theorem finalRound_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ) :
    PerfectlyComplete
      (finalRound (num_vars := num_vars) (degZ := degZ) (degX := degX) domain t)
      (relation domain) Set.univ := by
  rintro ⟨statement, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, finalRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal,
    Set.mem_univ, true_and, VerifierComp.eval_monadBind, VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨rs, rfl⟩, rfl⟩ := h_obs
  refine ⟨?_, Set.mem_univ _⟩
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  simp only [List.append_nil, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
  exact honest_finalRound domain statement f w h_rel rs

end Rounds

section Protocol

/-- Perfect completeness of a WHIR iteration. -/
theorem iteration_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (iteration (degZ := degZ) (degX := degX) domain domain' k t h_domain)
      (roundRelation domain 0) (roundRelation domain' 0) :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x)
    (tail := fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      codeSwitch (domain.subdomain k) domain' t y)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    ((foldOracle_perfectlyComplete domain k h_domain).bind
      (codeSwitch_perfectlyComplete (domain.subdomain k) domain' t))

/-- Perfect completeness of the last WHIR iteration. -/
theorem lastIteration_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (lastIteration (degZ := degZ) (degX := degX) domain k t h_domain)
      (roundRelation domain 0) Set.univ :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x)
    (tail := fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      finalRound (domain.subdomain k) t y)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    ((foldOracle_perfectlyComplete domain k h_domain).bind
      (finalRound_perfectlyComplete (domain.subdomain k) t))

/-- Perfect completeness of WHIR. -/
theorem whir_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars)
    (domains : Domains F params) :
    PerfectlyComplete (whir (degZ := degZ) (degX := degX) params domains)
      (roundRelation (domains.domain 0) 0) Set.univ :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun i ↦
      SumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (domains.log_order i)).bundle)
    (W := fun i ↦ WitnessPreSumcheck F (numVarsRec num_vars params.num_sumcheck_rounds i))
    (p := fun i ↦
      iterationProtocolSpec F (domains.log_order i) degZ degX (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (body := fun i x ↦
      iteration (domains.domain i) (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (domains.numVarsRec_le i) x)
    (tail := fun x ↦
      lastIteration (domains.domain params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        (params.num_queries params.num_whir_rounds) (domains.numVarsRec_le _) x)
    (fun i ↦ roundRelation (domains.domain i) 0)
    (fun i ↦
      iteration_perfectlyComplete _ _ _ _ (domains.numVarsRec_le i))
    (lastIteration_perfectlyComplete _ _ _ (domains.numVarsRec_le _))

/-- Completeness of WHIR with error `0`, for every challenge oracle. -/
theorem whir_completeness
    [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (whirProtocolSpec degZ degX params domains))) :
    (Choreo.oracleReduction (whir (degZ := degZ) (degX := degX) params domains)).completeness
      oracle (roundRelation (domains.domain 0) 0) Set.univ 0 :=
  (whir_perfectlyComplete params domains).completeness oracle

end Protocol

end Spec

end Whir

end
