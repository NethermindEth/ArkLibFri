/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data
public import ArkLib.ProofSystem.Whir.Spec.Legacy.FoldPSpec
public import ArkLib.ProofSystem.Whir.Spec.Shared.Folding
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: verifier of the fold phase -/

@[expose]
public section

namespace Whir

namespace Spec

section Accessors

variable {OSpecIdx : Type} {oSpec : OracleSpec OSpecIdx}
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ} {domain : Domain.SmoothCosetFftDomain log_order F}
  {log_order' : ℕ} {domain' : Domain.SmoothCosetFftDomain log_order' F}
  {num_vars : ℕ} {num_sumcheck_rounds : Fin (num_vars + 1)} {num_queries : ℕ}

abbrev Oracle
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (domain' : Domain.SmoothCosetFftDomain log_order' F)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :=
  OracleComp (
    oSpec +
    ([OracleStatementPre domain]ₒ +
    [(foldPSpec domain domain' num_sumcheck_rounds num_queries).Message]ₒ)
  )

namespace Oracle

/-- `fᵢ₋₁(x)` -/
def codeWord (x : domain) : Oracle oSpec domain domain' num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, x⟩)) pure

/-- `yᵢ,₀` -/
def outOfDomainAnswer : Oracle oSpec domain domain' num_sumcheck_rounds num_queries F :=
  OracleComp.queryBind (Sum.inr (Sum.inr ⟨foldPSpec.outOfDomainAnswer, ()⟩)) pure

end Oracle

namespace Challenges

def shiftQueries
    (challenges : (foldPSpec domain domain' num_sumcheck_rounds num_queries).Challenges) :
    Fin num_queries → Fin (2 ^ (log_order - num_sumcheck_rounds)) :=
  (challenges foldPSpec.shiftQueriesAndCombinationRandomness).1

def combinationRandomness
    (challenges : (foldPSpec domain domain' num_sumcheck_rounds num_queries).Challenges) : F :=
  (challenges foldPSpec.shiftQueriesAndCombinationRandomness).2

end Challenges

end Accessors

open Polynomial MvPolynomial in
noncomputable def foldVerifier
  {OSpecIdx : Type} (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {log_order' : ℕ}
  (domain' : Domain.SmoothCosetFftDomain log_order' F)
  (num_vars : ℕ)
  {degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (h_domain : num_vars ≤ log_order) :
  OracleVerifier
    oSpec
    (Statement F num_vars degZ degX × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementPre domain)
    (Statement F (num_vars - num_sumcheck_rounds) degZ degX)
    (OracleStatementPre domain')
    (foldPSpec domain domain' num_sumcheck_rounds num_queries) :=
    letI Pythia := Oracle oSpec domain domain' num_sumcheck_rounds num_queries
    {
      verify statement challenges :=
      /-
        2. Check main loop: For i = 1, ..., M - 1:
      -/
      let (whirStatement, sumcheckStatement) := statement
      let f_sub_i_sub_one : Fin (2 ^ log_order) → Pythia _ := fun i ↦
        Oracle.codeWord ⟨domain i, Domain.CosetFftDomain.mem_toFinset_self⟩
      /-
        a) Let gᵢ₋₁ := Fold(fᵢ₋₁, αᵢ₋₁).
      -/
      let g :=
        foldAtPointRec
          domain -- Lᵢ₋₁
          f_sub_i_sub_one -- fᵢ₋₁
          sumcheckStatement.challenges -- αᵢ₋₁
          (by omega)
      /-
        b) ... appropriate locations.
        NB: Technically, the appropriate locations are `f i` and `f (i + half)` in `foldAtPoint`.
      -/
      let shiftPoints := Challenges.shiftQueries challenges
      do
        /-
          Compute the points {gᵢ₋₁(zᵢ,ⱼ)}ⱼ∈[tᵢ₋₁] by querying fᵢ₋₁
        -/
        let gMapShiftpoints ← (Vector.finRange num_queries).mapM fun j ↦ g (shiftPoints j)
        let γᵢ : F := Challenges.combinationRandomness challenges
        let yᵢ₀ : F ← (Oracle.outOfDomainAnswer : Pythia _)
        let z0 := challenges foldPSpec.outOfDomainSample
        return nextStatement domain num_sumcheck_rounds whirStatement.weightPolynomial
          sumcheckStatement.target sumcheckStatement.challenges z0 yᵢ₀ shiftPoints γᵢ
          gMapShiftpoints.get

      outputOracle := Sum.inr {
        materializeOutput challenges oracles messages oracleIdx := match oracleIdx with
          | .CodeWord => messages ⟨0, rfl⟩
        simulateOutputQuery challenges := ⟨fun query => match query with
          | ⟨.CodeWord, x⟩ => OracleComp.queryBind
            (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, x⟩))
            (fun result => do return result)⟩
        simulateOutputQuery_eq := by
          intro challenges oStmt messages q
          rcases q with ⟨⟨_ | n, hn⟩, args⟩
          · rfl
          · omega
      }
    }

end Spec

end Whir

end
