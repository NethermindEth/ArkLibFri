/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

import ArkLib.ProofSystem.Whir.Spec.Shared.FoldingParams

/-!
# WHIR: the domain bound of the folding parameters

`FoldingParams num_vars log_order` requires `num_vars ≤ log_order`. One variable on the
one-point domain (`log_order = 0`), on which the fold of the honest constant-one word over
`ZMod 2` is `0`, has no parameters.
-/

open Whir.Spec

example : IsEmpty (FoldingParams 1 0) :=
  ⟨fun params ↦ absurd params.num_vars_le (by decide)⟩

example (num_vars log_order : ℕ) (params : FoldingParams num_vars log_order) (round : ℕ) :
    numVarsRec num_vars params.num_sumcheck_rounds round ≤
      subdomainRec_aux log_order params.num_sumcheck_rounds round :=
  params.numVarsRec_le round
