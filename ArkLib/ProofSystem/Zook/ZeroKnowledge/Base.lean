/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Base
public import ArkLib.Interactive.Security.UniformQueryZK.Defs

/-! # ZOOK: the simulator of the base case

The simulator of Lemma 7.3 of [CFW26] for the non-succinct protocol of Construction 7.2. It is a
uniform-query simulator that makes `t` queries to the input oracle. Zero knowledge of the script
`baseCase` with this simulator is `baseCase_hvzk` in `ZeroKnowledge/ScriptBase.lean`.

## Correspondence with [CFW26]

* `BaseView`: the verifier's view in Construction 7.2.
* `baseSimulator`: the simulator of Lemma 7.3.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open Interactive.UniformQueryZK

open OracleComp
open scoped RightActions

variable {R M «Σ» ι St S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [SampleableType R] [SampleableType ι]
  {ℓ r t t' : ℕ} {Ch : Set R} [SampleableType Ch]

variable (R M «Σ» Ch) in
/-- The verifier's view of the base case, except for the spot-check positions: the combination
randomness `γ`, the values of the mask word `g` at the spot-check positions, the mask claim `μ̃`,
and the answer `(f*, r*)`. -/
abbrev BaseView (ℓ r t : ℕ) : Type :=
  Ch × (Fin t → «Σ») × M × ((Fin ℓ → R) × (Fin r → R))

/-- The simulator of the base case. It samples the combination randomness and the answer, and
computes the mask claim and the queried values of the mask word from the checks of the verifier. -/
def baseSimulator (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St))
    (D : UniformQuery Unit Unit Unit t' S O) :
    UniformQuery (M × St) ι «Σ» t ((M × St) × Ch × ((Fin ℓ → R) × (Fin r → R)))
      (BaseView R M «Σ» Ch ℓ r t × ((Fin t' → Unit) × (Fin t' → Unit)) × O) where
  init x := do
    let γ ← $ᵗ Ch
    let ans ← $ᵗ ((Fin ℓ → R) × (Fin r → R))
    pure (x, γ, ans)
  decide s Q ay := do
    let d ← D.init ()
    let Qd ← $ᵗ (Fin t' → Unit)
    let o ← D.decide d Qd fun _ ↦ ()
    pure ((s.2.1, fun i ↦ Enc_C s.2.2 (Q i) - ay i <• (s.2.1 : R),
      ⟪sl s.1.2 0, s.2.2.1⟫ - s.1.1 <• (s.2.1 : R), s.2.2), (Qd, fun _ ↦ ()), o)

end Zook
