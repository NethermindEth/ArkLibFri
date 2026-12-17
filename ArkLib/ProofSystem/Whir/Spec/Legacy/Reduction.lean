/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Legacy.ProverFinal
public import ArkLib.ProofSystem.Whir.Spec.Legacy.VerifierFinal
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Composition

/-! # WHIR: the full oracle reduction -/

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def reductionRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (oSpec : OracleSpec OSpecIdx)
  (params : FoldingParams num_vars)
  (domains : Domains F params)
  (round : Fin params.num_whir_rounds) :
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound F num_vars degZ degX params.num_sumcheck_rounds round.castSucc)
    (OStmtIn  := OracleStatementRound domains round.castSucc)
    (WitIn    := WitnessRound F num_vars params.num_sumcheck_rounds round.castSucc)
    (StmtOut  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds round.succ)
    (OStmtOut := OracleStatementRound domains round.succ)
    (WitOut   := WitnessRound F num_vars params.num_sumcheck_rounds round.succ)
    (pSpec    := pSpecDefeqViable (domains.domain round) (domains.domain (round + 1))
                  num_vars degZ degX params.num_sumcheck_rounds
                  (params.num_queries round.1) round (params.num_sumcheck_rounds_lt
                  (round := round.castSucc))) :=
  oracleReduction
    oSpec
    (domains.domain round)
    (domains.domain (round + 1))
    (numVarsRec num_vars params.num_sumcheck_rounds round)
    ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := round.castSucc)⟩
    (params.num_queries round.1)
    (domains.numVarsRec_le round)


noncomputable def lastRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {num_vars degZ degX : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (params : FoldingParams num_vars)
  (domains : Domains F params) :
  letI round := params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds round
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨
      params.num_sumcheck_rounds round,
      params.num_sumcheck_rounds_lt (round := Fin.last _)
    ⟩
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round))
    (OStmtIn  := OracleStatementPre (domains.domain round))
    (WitIn    := WitnessPreSumcheck F remaining_vars)
    (StmtOut  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round) ×
                 Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut := OracleStatementPre (domains.domain round))
    (WitOut   := WitnessPreSumcheck F remaining_vars)
    (pSpec    := Sumcheck.Spec.pSpec F (degZ + degX) last_num_sumcheck_rounds) :=
  letI ω := domains.domain params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨
      params.num_sumcheck_rounds params.num_whir_rounds,
      (params.num_sumcheck_rounds_lt (round := Fin.last _))
    ⟩
  sumcheckReduction
    oSpec
    ω
    remaining_vars
    last_num_sumcheck_rounds

noncomputable def reduction
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (params : FoldingParams num_vars)
  (domains : Domains F params) :=
  OracleReduction.seqCompose
    (Stmt  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds)
    (OStmt := OracleStatementRound domains)
    (Wit   := WitnessRound F num_vars params.num_sumcheck_rounds)
    (R     := reductionRound oSpec params domains)

noncomputable def reductionWithLastRound
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (params : FoldingParams num_vars)
  (domains : Domains F params) :=
  OracleReduction.append
    (reduction (degZ := degZ) (degX := degX) oSpec params domains)
    (lastRound (degZ := degZ) (degX := degX) oSpec params domains)

noncomputable def reductionFinal
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {num_vars degZ degX : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (params : FoldingParams num_vars)
  (domains : Domains F params) :
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  letI domainRound := (domains.domain params.num_whir_rounds)
  let whirStatement := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound
  let sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
  OracleReduction
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementPre domainRound)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementPre domainRound)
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
  prover := proverFinal oSpec params domains
  verifier := verifierFinal oSpec params domains

section

open ProtocolSpec

/-- The protocol specification of the full WHIR oracle reduction: the WHIR rounds, the last
sumcheck, and the final step. -/
abbrev pSpecFull
    {F : Type} [Field F] [DecidableEq F]
    {num_vars : ℕ}
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (domains : Domains F params) :=
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
  (ProtocolSpec.seqCompose fun round : Fin params.num_whir_rounds ↦
    pSpecDefeqViable (domains.domain round) (domains.domain (round + 1))
      num_vars degZ degX params.num_sumcheck_rounds
      (params.num_queries round.1) round
      (params.num_sumcheck_rounds_lt (round := round.castSucc))) ++ₚ
  Sumcheck.Spec.pSpec F (degZ + degX) last_num_sumcheck_rounds ++ₚ
  pSpecFinal
    F
    (remaining_vars - last_num_sumcheck_rounds)
    (params.num_queries params.num_whir_rounds)
    last_num_sumcheck_rounds
    (domains.domain params.num_whir_rounds)

-- TODO why do these need declaring manually?
instance
    {F : Type} [Field F] [DecidableEq F]
    {num_vars : ℕ}
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (domains : Domains F params) :
    ∀ i, OracleInterface ((pSpecFull degZ degX params domains).Message i) :=
  instOracleInterfaceMessageAppend

instance
    {F : Type} [Field F] [DecidableEq F] [SampleableType F]
    {num_vars : ℕ}
    (degZ degX : ℕ)
    (params : FoldingParams num_vars)
    (domains : Domains F params) :
    ∀ i, SampleableType ((pSpecFull degZ degX params domains).Challenge i) :=
  instSampleableTypeChallengeAppend

noncomputable def reductionFinalFull
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (oSpec : OracleSpec OSpecIdx)
  (params : FoldingParams num_vars)
  (domains : Domains F params) :
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  letI domainRound := (domains.domain params.num_whir_rounds)
  OracleReduction
    (oSpec := oSpec)
    (StmtIn := StatementRound F num_vars degZ degX params.num_sumcheck_rounds
      (0 : Fin (params.num_whir_rounds + 1)))
    (OStmtIn := OracleStatementRound domains
      (0 : Fin (params.num_whir_rounds + 1)))
    (WitIn := WitnessRound F num_vars params.num_sumcheck_rounds
      (0 : Fin (params.num_whir_rounds + 1)))
    (StmtOut := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut := OracleStatementPre domainRound)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec := pSpecFull degZ degX params domains) :=
  OracleReduction.append
    (reductionWithLastRound (degZ := degZ) (degX := degX) oSpec params domains)
    (reductionFinal (degZ := degZ) (degX := degX) oSpec params domains)

end

#print axioms reductionFinalFull -- TODO(remove as the last thing WE EVER DO)

end Spec

end Whir

end Public
