/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes
public import ArkLib.ProofSystem.Whir.Spec.General.PSpec
public import ArkLib.ProofSystem.Whir.Spec.General.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.General.ProverFinal
public import ArkLib.ProofSystem.Whir.Spec.General.VerifierFinal

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def firstRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound
      F num_vars params.num_sumcheck_rounds ⟨0, params.num_whir_rounds_pos⟩)
    (OStmtIn  := OracleStatementPre domain)
    (WitIn    := WitnessPreSumcheck F num_vars)
    (StmtOut  :=
      StatementRound F num_vars params.num_sumcheck_rounds ⟨0, params.num_whir_rounds_pos⟩ ×
      Sumcheck.Spec.StatementRound
        F
        num_vars
        ⟨params.num_sumcheck_rounds 0, params.num_sumcheck_rounds_lt (round := 0)⟩
    )
    (OStmtOut := OracleStatementMid domain)
    (WitOut   := WitnessPreSumcheck F num_vars)
    (pSpec    := Sumcheck.Spec.pSpec F 2 (params.num_sumcheck_rounds 0)) :=
  sumcheckReduction
    oSpec
    domain
    num_vars
    ⟨params.num_sumcheck_rounds 0, params.num_sumcheck_rounds_lt (round := 0)⟩
    (by grind)

noncomputable def reductionRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
  (round : Fin params.num_whir_rounds) :
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   :=
      StatementRound F num_vars params.num_sumcheck_rounds round.castSucc ×
      Sumcheck.Spec.StatementRound
        F
        _
        ⟨
          params.num_sumcheck_rounds round.castSucc,
          params.num_sumcheck_rounds_lt (round := round.castSucc)
        ⟩
    )
    (OStmtIn  := OracleStatementRound domain params.num_sumcheck_rounds round.castSucc)
    (WitIn    := WitnessRound F num_vars params.num_sumcheck_rounds round.castSucc)
    (StmtOut  :=
      StatementRound F num_vars params.num_sumcheck_rounds round.succ ×
      Sumcheck.Spec.StatementRound
        F
        _
        ⟨
          params.num_sumcheck_rounds round.succ,
          params.num_sumcheck_rounds_lt (round := round.succ)
        ⟩
    )
    (OStmtOut := OracleStatementRound domain params.num_sumcheck_rounds round.succ)
    (WitOut   := WitnessRound F num_vars params.num_sumcheck_rounds round.succ)
    (pSpec    := pSpecDefeqViable
      domain
      num_vars
      params.num_sumcheck_rounds
      (params.num_queries round.val)
      round
      (params.num_sumcheck_rounds_lt (round := round.castSucc))
      (params.num_sumcheck_rounds_lt (round := round.succ))
    ) :=
  oracleReduction
    oSpec
    (subdomainRec domain params.num_sumcheck_rounds round)
    (numVarsRec num_vars params.num_sumcheck_rounds round)
    ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := round.castSucc)⟩
    ⟨params.num_sumcheck_rounds round.succ, params.num_sumcheck_rounds_lt (round := round.succ)⟩
    (by grind)
    (by grind)
    (params.num_queries round.val)

noncomputable def reduction
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  {num_vars : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :=
  OracleReduction.seqCompose
    (Stmt  := fun round =>
      StatementRound F num_vars params.num_sumcheck_rounds round ×
      Sumcheck.Spec.StatementRound F _ ⟨
        params.num_sumcheck_rounds round,
        params.num_sumcheck_rounds_lt (round := round)
      ⟩)
    (OStmt := OracleStatementRound domain params.num_sumcheck_rounds)
    (Wit   := WitnessRound F num_vars params.num_sumcheck_rounds)
    (R     := reductionRound oSpec domain params)

noncomputable def reductionWithFirstRound
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order num_vars : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:=
  OracleReduction.append
    (firstRound oSpec domain params)
    (reduction oSpec domain params)

noncomputable def reductionFinal
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  letI domainRound := (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
  let whirStatement := StatementRound F num_vars params.num_sumcheck_rounds lastRound
  let sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
  OracleReduction
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementMid domainRound)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementMid domainRound)
    (WitIn := WitnessPreSumcheck F remaining_vars)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        domainRound)
where
  prover := proverFinal oSpec domain params
  verifier := verifierFinal oSpec domain params

section

open ProtocolSpec

noncomputable def reductionFinalFull
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:=
  OracleReduction.append
    (reductionWithFirstRound oSpec domain params)
    (reductionFinal oSpec domain params)

end

#print axioms reductionFinalFull -- TODO(remove as the last thing WE EVER DO)

end Spec

end Whir

end Public
