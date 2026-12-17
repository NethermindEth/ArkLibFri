/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Shared.RoundTypes

/-! # WHIR: folding parameters -/

@[expose]
public section Public

namespace Whir

namespace Spec

section FoldingParams

@[grind cases]
structure FoldingParams (num_vars log_order : ℕ) where
  num_whir_rounds : ℕ
  num_sumcheck_rounds : ℕ → ℕ
  -- `Σ_{i = 0}^{M - 1} kᵢ ≤ m`
  sum_num_sumcheck_rounds_le : ∑ j : Fin (num_whir_rounds + 1), num_sumcheck_rounds j ≤ num_vars
  -- `|L₀| ≥ 2^m`
  num_vars_le : num_vars ≤ log_order
  num_queries : ℕ → ℕ

namespace FoldingParams

variable {num_vars log_order : ℕ}

@[grind .]
lemma num_sumcheck_rounds_lt
    {params : FoldingParams num_vars log_order} {round : Fin (params.num_whir_rounds + 1)} :
  params.num_sumcheck_rounds round < numVarsRec num_vars params.num_sumcheck_rounds round + 1 :=
  lt_numVarsRec_add_one_of_sum params.sum_num_sumcheck_rounds_le

/-- `|Lᵢ| ≥ 2^(mᵢ)`. -/
lemma numVarsRec_le (params : FoldingParams num_vars log_order) (round : ℕ) :
    numVarsRec num_vars params.num_sumcheck_rounds round ≤
      subdomainRec_aux log_order params.num_sumcheck_rounds round := by
  rw [numVarsRec_eq, subdomainRec_aux_eq]
  exact Nat.sub_le_sub_right params.num_vars_le _

end FoldingParams

end FoldingParams

end Spec

end Whir

end Public
