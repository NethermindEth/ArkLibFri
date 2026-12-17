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

section Honest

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
  sorry

/-- The honest fold keeps the relation (Claim 4.15 of [ACFY24b]). -/
theorem honest_foldRound
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order')
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k)
    (z0 : F)
    (c : (Fin t → Fin (2 ^ (log_order - k))) × F) :
    (((nextStatement domain k statement.weightPolynomial statement.target α z0
          ((LinearMvExtension.powAlgHom (fixPrefix _ k w.f_hat α).val).eval z0) c.1 c.2
          (fun j ↦ ProximityGap.iteratedFoldWord domain f k α (c.1 j)),
        (Fin.elim0 : Fin 0 → F)),
      encode domain' (fixPrefix _ k w.f_hat α)),
      (⟨fixPrefix _ k w.f_hat α⟩ : WitnessPreSumcheck F (num_vars - k))) ∈
      roundRelation domain' 0 := by
  sorry

/-- The honest final polynomial passes the final checks (Claim 4.15 of [ACFY24b]). -/
theorem honest_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k)
    (rs : Fin t → Fin (2 ^ (log_order - k))) :
    finalCheck domain k statement statement.target α (fixPrefix _ k w.f_hat α) rs
      (fun ℓ ↦ ProximityGap.iteratedFoldWord domain f k α (rs ℓ)) := by
  sorry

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
/-- Perfect completeness of the fold round. -/
theorem foldRound_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order') :
    PerfectlyComplete (foldRound (degZ := degZ) (degX := degX) domain domain' k t h_domain)
      (roundRelation domain k) (roundRelation domain' 0) := by
  classical
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, foldRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_simulateQ_liftChalChallenge, Choreo.support_simulateQ_liftChalOracle,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    eval_readFold domain _ _, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨z0, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  exact ⟨rfl, honest_foldRound domain domain' k h_domain h_domain' statement α f w h_rel z0 c⟩

/-- Perfect completeness of the final round. -/
theorem finalRound_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (finalRound (degZ := degZ) (degX := degX) domain k t h_domain)
      (roundRelation domain k) Set.univ := by
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, finalRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal,
    Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    eval_readFold domain _ _, VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨rs, rfl⟩, rfl⟩ := h_obs
  refine ⟨?_, Set.mem_univ _⟩
  simp only [List.append_nil, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
  exact honest_finalRound domain k h_domain statement α f w h_rel rs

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
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order') :
    PerfectlyComplete (iteration (degZ := degZ) (degX := degX) domain domain' k t h_domain)
      (roundRelation domain 0) (roundRelation domain' 0) :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x)
    (tail := fun x ↦ foldRound domain domain' k t h_domain x)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    (foldRound_perfectlyComplete domain domain' k t h_domain h_domain')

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
    k (body := fun j x ↦ sumcheckRound j x) (tail := fun x ↦ finalRound domain k t h_domain x)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    (finalRound_perfectlyComplete domain k t h_domain)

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
      iteration_perfectlyComplete _ _ _ _ (domains.numVarsRec_le i)
        (domains.numVarsRec_le (i + 1)))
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
