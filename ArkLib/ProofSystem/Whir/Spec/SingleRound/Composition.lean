/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.Reduction
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldVerifier
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldProver

@[expose]
public section

namespace Whir

namespace Spec

noncomputable def foldReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ)
: OracleReduction
    oSpec
    (StmtIn := (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtIn := (OracleStatementMid domain))
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F (num_vars - num_sumcheck_rounds)))
    (OStmtOut := (OracleStatementPre (domain.subdomain num_sumcheck_rounds)))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec := foldPSpec domain num_sumcheck_rounds num_queries)
where
  prover := foldProver oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries
  verifier :=
    foldVerifier oSpec domain num_vars num_sumcheck_rounds num_queries

noncomputable def oracleReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (prior_num_sumcheck_rounds : Fin (num_vars + 1))
  (current_num_sumcheck_rounds : Fin (num_vars - prior_num_sumcheck_rounds + 1))
  (h_prior_num_sumcheck_rounds : prior_num_sumcheck_rounds > 0)
  (h_current_num_sumcheck_rounds : current_num_sumcheck_rounds > 0)
  (num_queries : ℕ)
: OracleReduction
    oSpec
    (StmtIn :=
      Statement F num_vars ×
      Sumcheck.Spec.StatementRound F num_vars prior_num_sumcheck_rounds)
    (OStmtIn := OracleStatementMid domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut :=
      Statement F (num_vars - prior_num_sumcheck_rounds) ×
      Sumcheck.Spec.StatementRound
        F
        (num_vars - prior_num_sumcheck_rounds)
        current_num_sumcheck_rounds
    )
    (OStmtOut := OracleStatementMid (domain.subdomain prior_num_sumcheck_rounds))
    (WitOut := WitnessPreSumcheck F (num_vars - prior_num_sumcheck_rounds))
    (pSpec :=
      foldPSpec domain prior_num_sumcheck_rounds num_queries ++ₚ
      Sumcheck.Spec.pSpec F (deg := 2) current_num_sumcheck_rounds
    )
:= OracleReduction.append
  (foldReduction
    oSpec
    domain
    num_vars
    prior_num_sumcheck_rounds
    h_prior_num_sumcheck_rounds
    num_queries
  )
  (sumcheckReduction
    oSpec
    (domain.subdomain prior_num_sumcheck_rounds)
    (num_vars - prior_num_sumcheck_rounds)
    current_num_sumcheck_rounds
    h_current_num_sumcheck_rounds
  )

end Spec

end Whir

end
