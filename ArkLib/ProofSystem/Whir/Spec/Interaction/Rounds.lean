/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Shared.Folding
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: the rounds as `Choreo` scripts -/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Polynomial MvPolynomial
open scoped Interactive.Choreo.ProtocolNotation

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

variable (F) in
/-- A word on a domain of size `2 ^ log_order`, queried by index. -/
@[reducible]
def wordSlot (log_order : ℕ) : OracleSlot :=
  ⟨Fin (2 ^ log_order) → F, OracleInterface.instFunction⟩

variable (F) in
/-- A WHIR statement after `k` sumcheck rounds, with their challenges. -/
abbrev SumcheckStatement (num_vars degZ degX k : ℕ) : Type :=
  Statement F num_vars degZ degX × (Fin k → F)

omit [DecidableEq F] in
/-- The virtual oracle `Fold(f, α)`: a query reads `f` and folds the answers. -/
def foldMap
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : ℕ}
    (α : Fin k → F)
    (h : k ≤ log_order) :
    OracleMap (wordSlot F log_order).bundle (wordSlot F (log_order - k)).bundle where
  f w := foldAtPointRec (m := Id) domain w α h
  impl.toFun q :=
    foldAtPointRec domain (fun i ↦ liftM ((wordSlot F log_order).bundle.spec.query i)) α h q
  law w q := simulateQ_foldAtPointRec _ domain _ w (fun _ ↦ rfl) α h q

variable (F degZ degX) in
/-- The protocol spec of a sumcheck round: the round polynomial, then a challenge. -/
abbrev sumcheckProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (Polynomial.degreeLE F (degZ + degX : ℕ)) fun _ ↦
    OracleProtocolSpec.challenge F OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of a code switch: the new word, the out-of-domain sample and its answer,
then the shift queries and the combination randomness. -/
abbrev codeSwitchProtocolSpec (log_order' t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (Fin (2 ^ log_order') → F) OracleInterface.instFunction <|
    OracleProtocolSpec.challenge F <|
      OracleProtocolSpec.message F fun _ ↦
        OracleProtocolSpec.challenge ((Fin t → Fin (2 ^ log_order)) × F)
          OracleProtocolSpec.done

variable (F log_order) in
/-- The protocol spec of the final round: the final polynomial, then the final queries. -/
abbrev finalProtocolSpec (m t : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.message (F⦃≤ 1⦄[X Fin m]) fun _ ↦
    OracleProtocolSpec.challenge (Fin t → Fin (2 ^ log_order)) OracleProtocolSpec.done

/-- Sumcheck round `j` of `k`. -/
noncomputable def sumcheckRound
    {k : Fin (num_vars + 1)}
    (j : Fin k) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX j) (wordSlot F log_order).bundle
      (SumcheckStatement F num_vars degZ degX (j + 1)) (wordSlot F log_order).bundle
      (sumcheckProtocolSpec F degZ degX)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input (statement, α), oracles f, witness w
    prover sends h : Polynomial.degreeLE F (degZ + degX : ℕ) :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    verifier checks "sum" : h.val.eval 0 + h.val.eval 1 = statement.target
    verifier sends challenge a : F
    output ({ statement with target := h.val.eval a }, Fin.snoc α a), oracles f, witness w

/-- The end of the sumcheck: the claim is on the virtual oracle `Fold(f, α)`. -/
noncomputable def foldOracle
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order) :
    OracleScript
      (SumcheckStatement F num_vars degZ degX k) (wordSlot F log_order).bundle
      (Statement F (num_vars - k) degZ degX) (wordSlot F (log_order - k)).bundle
      OracleProtocolSpec.done
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F (num_vars - k)) :=
  protocol
    input (statement, α), oracles f, witness w
    output ⟨statement.target, statement.weightPolynomial.fold α⟩,
      oracles (foldMap domain α (by omega)).comp f,
      witness ⟨fixPrefix _ k w.f_hat α⟩

/-- The code switch, from a word on `L` to a word on `L'`. -/
noncomputable def codeSwitch
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ) :
    OracleScript
      (Statement F num_vars degZ degX) (wordSlot F log_order).bundle
      (SumcheckStatement F num_vars degZ degX 0) (wordSlot F log_order').bundle
      (codeSwitchProtocolSpec F log_order log_order' t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input statement, oracles f, witness w
    prover sends oracle g : Fin (2 ^ log_order') → F := encode domain' w.f_hat
    verifier sends challenge z0 : F
    prover sends y0 : F := (LinearMvExtension.powAlgHom w.f_hat.val).eval z0
    verifier sends challenge c : (Fin t → Fin (2 ^ log_order)) × F
    verifier queries vals j : F := f (c.1 j) for j < t
    output
      (nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2 vals,
        Fin.elim0),
      oracles g, witness w

/-- The final round. -/
noncomputable def finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ) :
    OracleScript
      (Statement F num_vars degZ degX) (wordSlot F log_order).bundle
      Unit OracleBundle.empty
      (finalProtocolSpec F log_order num_vars t)
      (WitnessPreSumcheck F num_vars) (WitnessPreSumcheck F num_vars) :=
  protocol
    input statement, oracles f, witness w
    prover sends f_hat : F⦃≤ 1⦄[X Fin num_vars] := w.f_hat
    verifier sends challenge rs : Fin t → Fin (2 ^ log_order)
    verifier queries vals ℓ : F := f (rs ℓ) for ℓ < t
    verifier checks "final" :
      finalCheck domain statement.weightPolynomial statement.target f_hat rs vals
    output ()

end Spec

end Whir

end
