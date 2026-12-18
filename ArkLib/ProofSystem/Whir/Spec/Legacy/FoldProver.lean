/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data
public import ArkLib.ProofSystem.Whir.Spec.Legacy.FoldPSpec
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: prover of the fold phase -/

@[expose]
public section

namespace Whir

namespace Spec

open Polynomial MvPolynomial in
structure ProverStateRound0
  {F : Type} [Field F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX

open Polynomial MvPolynomial in
structure ProverStateRound1
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : Fin (2 ^ log_order) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  ω_hat : WeightPolynomial F num_vars degZ degX
  sumcheck_target : F

open Polynomial MvPolynomial in
structure ProverStateRound2
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : Fin (2 ^ log_order) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX
  z0 : F

open Polynomial MvPolynomial in
structure ProverStateRound3
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  α : Fin num_sumcheck_rounds → F
  f_hat : F⦃≤ 1⦄[X Fin num_vars]
  g : Fin (2 ^ log_order) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  sumcheck_target : F
  ω_hat : WeightPolynomial F num_vars degZ degX
  y : F
  z0 : F

open Polynomial MvPolynomial in
structure ProverStateRound4
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_sumcheck_rounds : ℕ)
  (num_vars : ℕ)
  (degZ degX : ℕ)
where
  g : Fin (2 ^ log_order) → F
  g_hat : F⦃≤ 1⦄[X Fin (num_vars - num_sumcheck_rounds)]
  statement : Statement F (num_vars - num_sumcheck_rounds) degZ degX

open MvPolynomial in
noncomputable def foldProver
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  {log_order' : ℕ}
  (domain' : Domain.SmoothCosetFftDomain log_order' F)
  (num_vars : ℕ)
  {degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ) :
  OracleProver
    oSpec
    (Statement F num_vars degZ degX × Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    (OracleStatementPre domain)
    (WitnessPreSumcheck F num_vars)
    (Statement F (num_vars - num_sumcheck_rounds) degZ degX)
    (OracleStatementPre domain')
    (WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (foldPSpec domain domain' num_sumcheck_rounds num_queries)
where
  PrvState (round : Fin 5) := match round with
    | 0 => ProverStateRound0 domain num_sumcheck_rounds num_vars degZ degX
    | 1 => ProverStateRound1 domain' num_sumcheck_rounds num_vars degZ degX
    | 2 => ProverStateRound2 domain' num_sumcheck_rounds num_vars degZ degX
    | 3 => ProverStateRound3 domain' num_sumcheck_rounds num_vars degZ degX
    | 4 => ProverStateRound4 domain' num_sumcheck_rounds num_vars degZ degX

  input ins :=
    let whir_statement := ins.1.1.1
    let sumcheck_statement := ins.1.1.2
    let witness := ins.2
    {
      α := sumcheck_statement.challenges
      f_hat := witness.f_hat
      sumcheck_target := sumcheck_statement.target
      ω_hat := whir_statement.weightPolynomial
    }

  sendMessage msgIdx state := match msgIdx with
    | ⟨0, _⟩ => do -- send folded function
      let f_hat := state.f_hat
      let g_hat := fixPrefix _ num_sumcheck_rounds f_hat state.α
      let g := encode domain' g_hat
      let msg := g
      let newState := {
        α := state.α
        f_hat := f_hat
        g := g
        g_hat := g_hat
        sumcheck_target := state.sumcheck_target
        ω_hat := state.ω_hat
      }
      return (msg, newState)
    | ⟨1, h⟩ => nomatch h
    | ⟨2, _⟩ => do -- out of domain answer
      let g_hat := state.g_hat
      let y0 : F := (LinearMvExtension.powAlgHom g_hat.val).eval state.z0
      let msg := y0
      let newState := {
        α := state.α
        f_hat := state.f_hat
        g := state.g
        g_hat := state.g_hat
        sumcheck_target := state.sumcheck_target
        ω_hat := state.ω_hat
        y := y0
        z0 := state.z0
      }
      return (msg, newState)
    | ⟨3, h⟩ => nomatch h

  receiveChallenge msgIdx state := match msgIdx with
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => do -- receive out of domain sample
      return fun challenge => (
        let z0 : F := challenge
        let newState := {
          α := state.α
          f_hat := state.f_hat
          g := state.g
          g_hat := state.g_hat
          sumcheck_target := state.sumcheck_target
          ω_hat := state.ω_hat
          z0 := z0
        }
        newState
      )
    | ⟨2, h⟩ => nomatch h
    | ⟨3, _⟩ => do
      return fun challenge => {
        g := state.g
        g_hat := state.g_hat
        -- Fold(f, α)(z) = ĝ(pow(z, m - k)), see
        -- `ProximityGap.iteratedFoldWord_eq_evalOnPoints_powAlgHom` (Claim 4.15 of [ACFY24])
        statement :=
          nextStatement (domain.subdomain num_sumcheck_rounds) (state.ω_hat.fold state.α)
            state.sumcheck_target state.z0 state.y challenge.1 challenge.2
            (fun j ↦ (LinearMvExtension.powAlgHom state.g_hat.val).eval
              (domain.subdomain num_sumcheck_rounds (challenge.1 j)))
      }

  output state :=
    return ((state.statement, fun idx => match idx with | .CodeWord => state.g),
      { f_hat := state.g_hat })

end Spec

end Whir

end
