# WHIR soundness: handover

This file is a working note for whoever continues the WHIR soundness proofs on the branch
`Ferinko/reviewWHIR2-rebase`. Delete it before the branch goes to review.

## Goal

Close every `sorry` in the WHIR specification under `ArkLib/ProofSystem/Whir/Spec/`.
Soundness comes before completeness. Probabilistic steps go through the Foxglove program
logic and its adequacy theorems, not through VCVio's probability semantics. Rewriting a
program with the `simulateQ` laws is allowed.

## Check the state first

```
lake build ArkLib ArkLibTest 2>&1 | tail -1
lake build ArkLib 2>&1 | grep "declaration uses .sorry" | grep -v Foxglove
lake exe lint-style 2>&1 | grep "^error"
```

The build passes. The lint errors in `Subdomain.lean`, `Legacy/Lenses/OracleStatement.lean`
and `Legacy/Relations.lean` were there before this work.

## Remaining sorries

The interaction model is done: `whir_rbrSoundness` and `whir_completeness` depend only on
`propext`, `Classical.choice` and `Quot.sound`.

| File | Declaration | What it is |
|---|---|---|
| `Legacy/Soundness.lean` | `sumcheckReduction_rbrSoundness`, `oracleReduction_rbrSoundness`, `reductionFinalFull_rbrSoundness` | Composition. The legacy layer has no `seqCompose` round-by-round theorem; `append_rbrSoundness_of_pure_first` and `liftContext_rbrSoundness` exist. |
| `Legacy/Completeness.lean` | four `perfectCompleteness` statements | Not reduced to honest-prover lemmas yet. The interaction-model lemmas below should carry over. |

Order of work: the legacy compositions, then legacy completeness.

## What is proved and how

All in `Whir/Spec/Shared/Soundness.lean` unless noted.

- `prEvent_uniformSample_le_of_mass`: one uniform draw satisfies `p` with probability at most
  the uniform mass of `p`. Proof: `wp_uniformSample`, `WP_CONS` in the Iris proof mode,
  `ADEQUACY_PROB`. Every challenge spec starts with it.
- `prEvent_mk_bind_pure_eq_zero` and `wp_bind_pure_sure`: a program that draws a state and
  returns a fixed optional value. Proof: `wp_law`, `WP_PURE`, `wp_bind_law`, `SURE_DIRAC`,
  `ADEQUACY_SURE`. The two legacy verifier specs end with it.
- Pure uniform-mass bounds: `finalCheck_mass` (Theorem 5.2 item 5), `oodCollision_mass`
  (Lemma 4.25), `shift_mass` (Claim 5.4). Helpers: `encode_mem_constrainedCode`,
  `unifFintype_forall_mem`, `unifFintype_toOuterMeasure`, `card_filter_eval_eq_lt`,
  `evalOnPoints_injOn`, `sum_eval_mul_eval_eqPolynomial`, `weightConstraint_add_iff`,
  `card_agree_div_le`.
- `Legacy/Soundness.lean`: `foldVerifier_run` and `verifierFinal_run` compute the simulated
  verifier as `pure …` or `failure`. They use `simulateQ_foldAtPointRec`,
  `foldAtPointRec_hom` (`Shared/Folding.lean`) and the traversal lemmas in
  `Shared/Utils.lean` (`vector_mapM_hom_of_pure`, `simulateQ_run_bind_of_pure`,
  `simulateQ_run_vector_mapM_of_pure`, `simulateQ_run_pure`, `simulateQ_run_bind`).
- `Utils.foldWeight_elim0`: `foldWeight w Fin.elim0 = w`.
- `Shared/SumcheckRound.lean`, Claim 5.3: `sumcheckRound_mass` is the one-level bound, from
  `folding_reflects_balls` at `k = 1` and `foldWord_eq_evalOnPoints_powAlgHom`. The honest
  round polynomial is `roundPolynomial`, with `eval_roundPolynomial`,
  `eval_zero_add_eval_one_roundPolynomial`, `sum_eval_foldWeight_fixFirst` and
  `natDegree_roundPolynomial_le`. `foldWeight_foldWeight` composes two weight folds. Both
  `sumcheck_challenge_spec`s derive from `sumcheckRound_mass`.
- `Interaction/Completeness.lean`: `sum_eval_foldWeight_fixPrefix` equates the WHIR weight
  constraint after the rounds `α` with the sumcheck relation `Sumcheck.Spec.relationRound` for
  `ŵ(f̂(X), X)`. `honest_sumcheckRound` then uses the sumcheck lemmas
  `projected_sum_of_relationRound` and `relationRound_projected_output`. `honest_foldOracle`
  uses `iteratedFoldWord_eq_evalOnPoints_powAlgHom` and `fixFirstVariablesOfMQP_eq_bind₁`, with
  `k = 0` handled on its own. `honest_codeSwitch` uses `weightConstraint_add_iff`.

## Plan for `sumcheck_challenge_spec` (Claim 5.3), now done

Prove one pure lemma at one fold level, then derive both specs from it.

### The one-level lemma

For `ω : SmoothCosetFftDomain n' F`, `d` with `1 ≤ d ≤ n'`, a weight
`W : MvPolynomial (Fin (d + 1)) F` with `degreeOf 0 W ≤ degZ` and
`degreeOf i.succ W ≤ degX`, a word `g` on `ω` and `h : Polynomial.degreeLE F (degZ + degX)`:

```
(PMF.unifFintype F).toOuterMeasure
  {a | h.val.eval 0 + h.val.eval 1 = σ ∧
       δᵣ(foldWord ω g 1 a,
          ReedSolomon.constrainedCode (ω.subdomain 1) (d - 1)
            (Utils.foldWeight W ![a]) (h.val.eval a)) ≤ δ}
  ≤ sumcheckError F degZ degX ℓ err
```

Hypotheses: `g` is `δ`-far from `constrainedCode ω d W σ`; `IsListDecodable` of
`RS[ω, 2^d]` at `δ` with `ℓ`; `mcaError (univariatePowersGenerator F 1) RS[ω.subdomain 1, 2^(d-1)] δ ≤ err`;
`δ < 1 - rate`.

State it with `d - 1`, not `d' + 1`. In the proof, `obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1` makes
`d - 1` reduce to `d'`. In the specs `d := num_vars - j`, and `num_vars - j - 1` is
definitionally `num_vars - (j + 1)`, so no casts appear.

### Steps of the proof

1. **Correlated agreement.** `ProximityGap.folding_reflects_balls`
   (`Data/CodingTheory/ProximityGap/Folding/ListDecodability.lean`, sorry-free) with
   `[FoldingContext 1 d n']`. It needs `IsMCAGenerator G ε_mca code'`, which quantifies over
   every radius; build `ε_mca` as `err` at `δ` and `1` elsewhere, using `mcaError_le_one`.
   Its conclusion is a `Pr{let α ←$ᵗ F}[…]` bound. Turn it into a uniform mass with VCVio's
   `prEvent_uniformSample` and `unifFintype_toOuterMeasure`.
2. **Outside the bad set**, a codeword `v` of `RS[ω.subdomain 1, 2^(d-1)]` that is `δ`-close to
   `foldWord ω g 1 a` is `foldWord ω u 1 a` for some `u ∈ RS[ω, 2^d]` in the `1`-wise block
   list of `g`. Use `blockRelDistanceBall_zero` for the `0`-wise list. Block-close implies
   close, so `u` lies in the ordinary list, of size at most `ℓ`
   (`IsListDecodable.finset_card_le`, as in `oodCollision_mass`).
3. **Decoding the fold.** `iteratedFoldWord_eq_evalOnPoints_powAlgHom`
   (`Folding/Multilinear.lean`) at `k = 1` gives the decoded polynomial of `foldWord ω u 1 a`
   as `û` with its first variable set to `a`. Relate `foldWord … 1 a` to
   `iteratedFoldWord … 1 ![a]` with `iteratedFoldWord_succ` and `iteratedFoldWord_zero`.
4. **Round polynomial.** Draft definitions, to go in a new file
   `Shared/SumcheckRound.lean`:

   ```lean
   noncomputable def roundAssignment (b : Fin (d - 1) → Fin 2) : Fin d → Polynomial F :=
     fun x ↦ if x.val < 1 then Polynomial.X
       else Polynomial.C (((b ⟨x.val - 1, by have := x.isLt; omega⟩ : Fin 2) : ℕ) : F)

   noncomputable def roundPolynomial (u : MvPolynomial (Fin d) F)
       (W : MvPolynomial (Fin (d + 1)) F) : Polynomial F :=
     ∑ b : Fin (d - 1) → Fin 2,
       W.eval₂ Polynomial.C
         (Fin.cases (u.eval₂ Polynomial.C (roundAssignment b)) (roundAssignment b))

   noncomputable def fixFirst (u : MvPolynomial (Fin d) F) (a : F) :
       MvPolynomial (Fin (d - 1)) F :=
     aeval (fun i : Fin d ↦ if i.val < 1 then C a
       else (X ⟨i.val - 1, by have := i.isLt; omega⟩ : MvPolynomial (Fin (d - 1)) F)) u
   ```

   The `omega` side goals need `x.isLt` in context, as written above. Three lemmas:
   - `(roundPolynomial u W).eval a = ∑ b, eval (toWeightAssignment (fixFirst u a) b) (Utils.foldWeight W ![a])`.
     Use `MvPolynomial.eval₂_comp_left` to push `Polynomial.evalRingHom a` and
     `MvPolynomial.eval ρ` through `eval₂`, then compare the assignments variable by
     variable. `Polynomial.eval_finset_sum` is the sum lemma.
   - `eval 0 + eval 1 = ∑ b' : Fin d → Fin 2, eval (toWeightAssignment u b') W`, by
     splitting `b'` into its first bit and the rest (`Fin.consEquiv` after
     `obtain ⟨d', rfl⟩`).
   - `natDegree (roundPolynomial u W) ≤ degZ + degX` for multilinear `u`. Needs a lemma
     `natDegree (p.eval₂ Polynomial.C g) ≤ ∑ v, degreeOf v p * natDegree (g v)`;
     `Utils.degreeOf_eval₂_C_le` is the multivariate analogue to copy from.
5. **Counting.** For `u` in the list, `u ∉ constrainedCode ω d W σ` because `g` is far, so
   `roundPolynomial û W` and `h` differ at `0` or `1`, hence are distinct, hence agree at no
   more than `degZ + degX` points (`card_filter_eval_eq_lt`). Union over the list with
   `card_filter_exists_le` (`Data/Finset/QueryCount.lean`). Total:
   `err + ℓ · (degZ + degX) / |F| ≤ sumcheckError`.

### From the lemma to the specs

- `iteratedFoldWord domain f (j + 1) (Fin.snoc α a) = foldWord (domain.subdomain j) (iteratedFoldWord domain f j α) 1 a`
  by `iteratedFoldWord_succ`, `Fin.snoc_castSucc`, `Fin.snoc_last`.
- `(domain.subdomain j).subdomain 1 = domain.subdomain (j + 1)` is `subdomain_subdomain_one`.
- A new lemma `foldWeight (foldWeight ŵ α) ![a] = foldWeight ŵ (Fin.snoc α a)`.
- Then `prEvent_uniformSample_le_of_mass` as in the other three specs.

## Things that cost time

- ArkLib defines global notations `X` and `Y` for `Polynomial.X`
  (`Data/Polynomial/Trivariate.lean`). A binder named `X` or `Y` does not parse. Use other
  names in Foxglove postconditions.
- `open Foxglove Iris BI` makes `wp` ambiguous. Write `Foxglove.wp`.
- `Foxglove`'s adequacy theorems need `Inhabited` on the result type. For a field use
  `have : Inhabited F := ⟨0⟩`; for a state type use `⟨init.defaultResult⟩`.
- Oracle specs in generic lemmas need `OracleSpec.{0, 0}`, or `OptionT.mk` fails on universes.
- `2 ^ log_order ^ t` parses as `2 ^ (log_order ^ t)`.
- `⊤` is ambiguous under `open ENNReal Finset`; write `∞`.
- `if_pos`, `if_neg`, `dif_pos` are deprecated: `ite_eq_left`, `ite_eq_right`,
  `dite_eq_left`.
- A second `lake build` in the same checkout waits for the first.
- Explore with a scratch file that imports the module and `lake env lean file.lean`. It is
  much faster than rebuilding the library.
- `folding_reflects_balls` times out unless `d` and `n` are given explicitly.
- `simpa … using h` checks the result at reducible transparency, so it rejects goals that differ
  only by `n - (j + 1)` against `n - j - 1` or by eta. Use `simp only … at h; exact h`.
- A `rw` under `fixPrefix` fails on the dependent subtype. State the equation on `.val` with
  explicit types and rewrite with it.

## Dependencies

`lakefile.toml` pins:

- `VCVio` and `VCVioFoxglove` (a sub-directory of the same repository) at branch
  `julek/foxglove-interp`. This brings in `foxglove` (NethermindEth/Foxglove) and `iris-lean`.
- `CompPoly` at branch `julek/vector-pushFront-v4.36`, which renames `Vector.cons` to
  `Vector.pushFront`. iris-lean defines the same name, and without the rename `ArkLib.lean`
  cannot import both. The upstream pull request is Verified-zkEVM/CompPoly#471, against a
  `main` that is already on Lean v4.37.0.

Rules added for this work: `wp_law`, `lawPMF`, `lawPMF_apply` in Foxglove
(`Rules/WP/Law.lean`, `Adequacy.lean`), and `wp_uniformSample` in
`VCVioFoxglove/OracleComp/Bridge.lean`.

## Conventions the owner asked for

- Minimal, clean diffs. No comments in code beyond docstrings.
- Stay close to the paper [ACFY24b] (ePrint 2024/1586).
- Do not commit or push unless asked.
- `AGENTS.md` is binding: no `maxHeartbeats`, no new axioms, files at most 1500 lines, every
  file under `ArkLib/` uses the module system.
