/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Shared.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.Legacy.PSpec
public import ArkLib.ProofSystem.Whir.Spec.Shared.Utils

/-! # WHIR: prover of the final step -/

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def proverFinal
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
  letI whirStatement := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound
  letI sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
  OracleProver
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementPre domainRound)
    (WitIn := WitnessPreSumcheck F remaining_vars)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementPre domainRound)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        domainRound
    ) :=
    letI lastRound := Fin.last params.num_whir_rounds
    let remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
    letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := lastRound)⟩
    letI domainRound := (domains.domain params.num_whir_rounds)
    letI whirStatement := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound
    letI sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
    {
    PrvState := fun _ ↦
      (
        (whirStatement × sumcheckStatement) ×
        (∀ j, OracleStatementPre domainRound j)
      ) ×
      WitnessPreSumcheck F remaining_vars

    input := id
    sendMessage := fun i state ↦
      match i with
      | ⟨0, _⟩ =>
        pure
          ⟨MvPolynomial.fixPrefix _
            ⟨params.num_sumcheck_rounds params.num_whir_rounds,
              params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
            state.2.f_hat state.1.1.2.challenges, state⟩
      | ⟨1, h⟩ => nomatch h
    receiveChallenge := fun i s ↦
      match i with
      | ⟨0, h⟩ => nomatch h
      | ⟨1, _⟩ => pure fun _ ↦ s
    output := fun x ↦ pure x
    }

end Spec

end Whir

end Public
