/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Shared.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.Legacy.PSpec
public import ArkLib.ProofSystem.Whir.Spec.Shared.Folding
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: verifier of the final step -/

@[expose]
public section Public

namespace Whir

namespace Spec

open MvPolynomial in
noncomputable def verifierFinal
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
  OracleVerifier
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementPre domainRound)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementPre domainRound)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        domainRound) where
  verify s challenges := do
    let remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
    let k := params.num_sumcheck_rounds params.num_whir_rounds
    let αs : Fin k → F := s.2.challenges
    let f_hat_M : F⦃≤1⦄[X Fin (remaining_vars - k)] ←
      OracleComp.queryBind
      (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, ()⟩))
      (fun x => do return (.some x))
    let rs := challenges ⟨1, rfl⟩
    let ω := domains.domain params.num_whir_rounds
    let gs : Vector F (params.num_queries params.num_whir_rounds) ←
      (Vector.finRange (params.num_queries params.num_whir_rounds)).mapM (fun ℓ =>
        foldAtPointRec
          ω
          (fun i => OptionT.mk (OracleComp.queryBind
            (Sum.inr (Sum.inl ⟨.CodeWord, i⟩))
            (fun y => pure (some y))))
          αs
          (Nat.lt_succ_iff.mp
            ((params.num_sumcheck_rounds_lt (round := Fin.last _)).trans_le
              (Nat.succ_le_succ (domains.numVarsRec_le _))))
          (rs ℓ))
    -- Decision phase - 3) a) and 3) c)
    guard (finalCheck ω
      ⟨k, params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      s.1 s.2.target αs f_hat_M rs gs.get)
    return s
  outputOracle := Sum.inl {
    embed := ⟨Sum.inl, Sum.inl_injective⟩
    hEq _ := rfl
    outputInterface_heq _ := HEq.rfl
  }

end Spec

end Whir

end Public
