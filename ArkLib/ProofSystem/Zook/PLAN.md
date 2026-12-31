# ZOOK formalisation: working plan

Working note for the ZOOK IOPP of Chiesa, Fenzi and Weissenberg (ePrint 2026/391, the PDF in this
folder). Delete it before the branch goes to review.

## Decisions (from the owner, 2026-12-22)

- Formalise the whole IOPP of Theorem 10.2, in a legacy (`OracleReduction`) and an interaction
  (`Choreo`) model, and prove round-by-round soundness.
- Work only inside `ArkLib/ProofSystem/Zook/`. Do not touch `ArkLib/ProofSystem/Whir/`. This is not
  a port of WHIR; the WHIR `Spec/` folder is only the model for the layout.
- Generality as in the paper: a ring `R` that need not be commutative, a right `R`-module `M`,
  challenges from a finite set `C ⊆ Z(R)`.
- A definition in `Defs.lean` or `SoundnessRelations.lean` that disagrees with the paper or blocks
  a proof may be changed. Keep the diff small and report each change.

## Structure of the protocol

Theorem 10.2 iterates, for `i ∈ [n - 1]`:

1. the zero-knowledge sumcheck IOR (Construction 6.4, Theorem 6.3, Lemma 6.6), from
   `R_{C^{≡2^k}, sl}` to `R_{C^{+p}, sl'}`;
2. the zero-knowledge code-switching IOR (Section 9.4, Lemmas in 9.6);

and ends with the non-succinct base case (Section 7, soundness in 7.2). The errors are the
`ϵᵢ₁ … ϵᵢ₄`, `ϵ_base₁`, `ϵ_base₂` of `Defs.lean` (page 74 of the paper).

## Target layout

```
Zook/Defs.lean                 existing: codes, linear forms, fold, mask polynomial, errors
Zook/SoundnessRelations.lean   existing: relationPre (Def 5.7), relationMid (Lemma 6.6 state)
Zook/Shared/Polynomial.lean    M_{<d}[X] as coefficient vectors, evaluation, root-count error
Zook/Shared/Sumcheck.lean      honest round polynomials, statement updates, pure soundness bounds
Zook/Shared/CodeSwitch.lean    Section 9 data and bounds
Zook/Shared/Base.lean          Section 7 data and bounds
Zook/Interaction/{Sumcheck,CodeSwitch,Base,Protocol,Soundness}.lean
Zook/Legacy/{…}.lean
```

## Order of work

1. `Shared/Polynomial.lean`.
2. Construction 6.4 in the interaction model, then Lemma 6.6 with languages obtained from
   `relationPre` and `relationMid` by quantifying over the witness.
3. The code switch, then the base case, each with its relation written first.
4. Composition (Theorem 10.2) in the interaction model.
5. The legacy model, reusing every `Shared/` bound.

## Design notes

- Soundness in the interaction layer is stated on languages. The relations of
  `SoundnessRelations.lean` carry an explicit witness, so the language is `∃ witness, relation`.
- Avoid `k - j` in types where the paper splits `{0,1}^k`. Index every table by the full
  hypercube `BHypercube k` and select coordinates by position, as `Whir.Spec.Utils.foldWeight`
  does. `Defs.lean` uses `j + k` for the same reason.
- The errors `ϵ_pil` and `ϵ_mca` are defined as suprema of probabilities, so each bound is an
  instance of `le_iSup` once the bad event has the shape of the definition.
- The honest round polynomial has an explicit coefficient form. With `χ₀ = 1 - X`, `χ₁ = X`:
  `ĥ_j(X) = ∑_c m_u · s_{c,(u,e)} · eq(c_{<j}, γ) · χ_{c_j}(X) · pow_e(γ, X, c_{>j})`
  `       + ∑_{c, c' equal after j} ⟨sl_c, f_{c'}⟩ · eq(c_{<j}, γ) · eq(c'_{<j}, γ) · χ_{c_j}(X) · χ_{c'_j}(X) · ε`.
  No polynomial ring over a noncommutative `R` is needed.
- ArkLib has global notations `X` and `Y` for `Polynomial.X`. Do not use them as binder names.
- The retired-probability gate forbids `PMF` in ArkLib declarations. Use `Pr{…}[…]` and the
  bridge lemma `Foxglove.prEvent_uniformSample_le_of_card` for a uniform draw.

## Status

Done, uncommitted:

- `Shared/Polynomial.lean`: `UniPoly M d` and `UniPoly.eval`.
- `Shared/Sumcheck.lean`: `honestMaskSum` and `honestRoundPoly`, the honest messages of
  Construction 6.4 as coefficient vectors. Not yet proved equal to the paper's `∑_b H(γ, X, b)`.
- `Interaction/Sumcheck.lean`: `maskRound`, `sumcheckRound`, `foldOutput`, their composition
  `sumcheck`, and the virtual oracle `foldMap`.

- `Interaction/SumcheckSoundness.lean`: `inputLanguage`, `midLanguage`, `outputLanguage`, the
  errors `maskError`, `roundError`, `sumcheckError`, and `sumcheck_rbrSoundness`.
- `mask_challenge_spec` (Lemma 6.6 item 1) is proved. It needs only an injective encoding and a
  finite challenge set. Its lemmas are in `Shared/Bounds.lean`: `Enc_C_flat_injective`,
  `Enc_C_flat_mem_ic`, `prEvent_affine_eq_zero_le`.
- `maskRound_rbrSoundness` is therefore free of `sorry`.

- `round_challenge_spec` (Lemma 6.6 item 2) is proved, so `sumcheck_rbrSoundness` depends only on
  `propext`, `Classical.choice` and `Quot.sound`. It needs central challenges, a linear injective
  encoding, `δ` below the minimum distance, a finite challenge set, and `3 ≤ dₛ` (Construction
  6.4 asks for the same bound). The pieces:
  - `Shared/RoundCore.lean`: `round_core`, the probabilistic argument for an arbitrary additive
    code and claim function. The event splits into a failure of mutual correlated agreement and a
    union over `halfCandidates`, the pairs of codewords close to the two halves of the fold.
  - `Shared/PolyFun.lean`: `PolyFun d F`, "`F` is a polynomial of degree below `d` at central
    points", with closure lemmas. This replaces a polynomial ring over `R`.
  - `Shared/Fold.lean`: one fold of a word (`fold_succ`), of a message (`foldFlat`, `foldMsg`),
    of its encoding (`Enc_C_flat_fold`, Lemma 3.34), and of the claim (`claim_step`, equation (8)).
  - `Shared/Bounds.lean`: agreement sets against `δᵣ`, uniqueness below the minimum distance,
    `joinHalves`, and surjectivity of the flat encoding onto the interleaved code.

- The code switch (Construction 9.9, Theorem 9.8) is written and `codeSwitch_rbrSoundness`
  (Lemma 9.11) is proved, with errors `Λ(C', δ')² / 2 · ε_ood` and
  `(1 - δ)^t + Λ(C', δ') · ε_zero`. It is stated for arbitrary codes `C ⊆ (M^w)^m` and `C'`, as
  in the paper, between the languages `relaxedLanguage` of `R_tilde_C_sl`.
  - `Shared/CodeSwitch.lean`: `generatorForm` (Definition 9.6), `padForm`, the output form
    `switchForm` and the batched claims `switchClaims`.
  - `Shared/CodeSwitchBounds.lean`: `ood_challenge_spec` (Lemma 9.1), `shift_challenge_spec`
    (queries and batching), and the probability lemmas they use.
  - `Interaction/CodeSwitch.lean`, `Interaction/CodeSwitchSoundness.lean`: the script and its
    round-by-round soundness.
  - Hypotheses: `Enc_C` linear, `Enc_C'` injective, `ze` central, the two zero-evader bounds.
    `Σ'` needs no structure and `R` need not be finite.
  - The padding `r_ood` and the randomness `r'` are fields of the witness. The paper's prover
    samples them. This matters for zero knowledge only.

- The base case (Construction 7.2) is written and `baseCase_rbrSoundness` (Lemma 7.4) is proved,
  with errors `ϵ_mca(C, δ) + Λ(C^{≡2}, δ) · ϵ_pil(C, 1, 2)` and `(1 - δ)^t`, from
  `relaxedLanguage` to `Set.univ`. `Shared/Base.lean` has `base_core` (the abstract combination
  step), `base_challenge_spec` and `spot_challenge_spec`; `Interaction/Base.lean` has the script
  and the theorem. Hypotheses: `Enc_C` linear and injective, `δ` below the minimum distance, a
  finite challenge set. Central challenges are not needed. The mask `(g, r')` is a field of the
  witness.

- The composition is done: `zook_rbrSoundness` (Theorem 10.2) in `Interaction/Protocol.lean`,
  axiom-clean.
  - `Interaction/Stage.lean`: `stage` (Theorem 9.12) is the mask round, the sumcheck rounds,
    `foldOutput`, the zero-round script `toSwitch` and the code switch. `plusEnc` is the encoding
    of `C^{+p}` and `sumcheckForm` the form `sl_sc`. `stage_rbrSoundness` goes from
    `inputLanguage` of one interleaved code to `inputLanguage` of the next.
  - `Interaction/Protocol.lean`: the codes and sizes are families over the stage index;
    `zookState` and `zookForm` build the state and the form by recursion. `zook` is `N` stages,
    `toBase`, then `baseCase` on the flat linear map `Enc_C_flatₗ` of the last interleaved code.
  - Differences from the paper: one dimension identity per stage,
    `ℓᵢ + aᵢ + p + rᵢ + r_ood,i = 2^K' ℓ' + 2^K' a'`, instead of two; the base case runs on the
    interleaved code for any `K N`, and its distance hypothesis is on that code; the functions
    that carry the prover's state between protocols are parameters of `stage` and `zook`.
  - `codeSwitch` takes a function `next` for its output witness.
  - A named instance `zookProtocolSpec.hasUniformChallenges` keeps instance terms small; without
    it the search for the challenge samplers of the whole protocol fails.

- Perfect completeness is done: `zook_perfectlyComplete` and `zook_completeness` in
  `Interaction/Completeness.lean`, axiom-clean, for `exactRelation` (`R_C_sl` with the message and
  the randomness as the witness). It needs central challenges, central `ze`, linear encodings and
  `3 ≤ dₛ`.
  - The provers of the code switch and the base case now sample their randomness
    (`prover runs … ← $ᵗ …`), so the scripts need `[SampleableType R]`.
  - The sumcheck prover's state is `FoldedWitness`: the number of variables left and the folded
    message. `foldWitness` folds it once per round, and `plusWitness` reads it as a message of
    `C^{+p}` at the end. `Shared/Sumcheck.lean` (the old unverified honest messages) is deleted.
  - The honest round polynomial is `stepPoly`, chosen by `Classical.choice` from `claim_step`.
    The scripts that send it (`sumcheckRound`, `sumcheck`, `stage`, `zook`) are noncomputable.
    To make it computable, turn the closure lemmas of `PolyFun` into operations on coefficient
    vectors and build the polynomial from them; only `stepPoly_spec` is used downstream.
  - The masks are free per row (`rowMasks`), as in `relationPre`. The structured masks `s_b(σ)` of
    Construction 6.4 (`Enc_C_flat'`, `relationPreZK`) matter for zero knowledge only.

- Zero knowledge (Sections 4, 7.1 and 9.5) is started, in `ZeroKnowledge/`, axiom-clean.
  - `View.lean`: an `Execution` is the honest run of an oracle reduction as a `ProbComp`. It
    returns the verifier's view, its queries to the input oracle, the output statement and
    witness, and the data under the output oracle. `UniformQuery` is a uniform-query distinguisher
    or simulator, `extView` the extended view (Definition 4.1), `HVZKOn` the distance statement
    for one distinguisher and one input distribution. `HVZKOn.comp` and `HVZKOn.comp_fresh` are
    Theorem 4.7; `Execution.fresh` is fresh output and `Execution.comp_fresh` its preservation.
  - `Encoding.lean`: `IsZKEncoding` (Definition 3.21) and `IsPrivateZeroEvader` (Definition 9.2).
  - `Base.lean`: `baseExecution_hvzk` (Lemma 7.3), perfect.
  - `CodeSwitch.lean`: `switchExecution_hvzk` (Lemma 9.10), error `ζ_C' + ζ_ze`.
  - The executions restate the constructions. They are not derived from the `Choreo` scripts:
    `jointRun` has bind laws for supports only, and the script's verifier has no query log.
  - Query counts are exact, not bounds.

- The output form of the code switch is built as in the paper (`Shared/CodeSwitch.lean`):
  `zeForm` (Definition 5.2), `padForm` (5.4), `stackForm`, `appendForm` and `batchForm` (5.5).
  `switchForm` is `ze[0^{r+r_ood}(sl), (ze_ood,i)ᵢ, (0^{r_ood}(sl_C))ᵢⱼ]`, its state is
  `SwitchState = St × (Fin tood → Dood) × (Fin t × Fin w → ι × Fin w) × Dze`, and the verifier
  outputs `switchState st ρood xs ρ`. `StageState` and `zookState` take `tood` and `w`.

Zero knowledge, still to do, in this order:

1. Done. Claims 3.24 and 3.26 in `ZeroKnowledge/Interleave.lean`: `IsZKEncoding.rows` (every
   choice of the masks of the rows, uniform seeds, error `2^k ζ_C`) and `IsZKEncoding.flat'`
   (the encoding `Enc_C_flat'` with a uniform mask `σ` and uniform seeds). The hybrid argument is
   `prodAns_tvDist_le`. `Shared/Mask.lean` has `s_b_injective`.
2. Done. Lemma 6.2 for `dₛ = d + 2`.
   - `Shared/MaskSumcheck.lean` works on the columns `A e i = ∑ᵤ mᵤ · σᵢᵤₑ`. Fixing the first
     variable to `x` maps the coefficients `(a₀, a₁, …)` of `∑ᵢ aᵢ Xᵢ₊₁ ⋯ Xₖ` to
     `(a₁ + a₀ x, a₂, …)`, and every definition is a recursion on the number of variables along
     this step: `maskSum`, `maskWeightSum`, `maskTotal`, `maskRoundPoly` (explicit coefficients,
     computable), `maskRounds`, `Consistent` (the set `T_γ`). `consistent_maskRounds` and
     `exists_maskRounds_eq` are item 2; `maskTotal_add`, `maskRounds_add` are additivity.
   - `Shared/MaskTranscript.lean`: `maskFix`, `s_hat_cons`, `maskCols`, `maskPolyAt` (the mask
     polynomial with weights for a fixed prefix), `sum_maskPolyAt` and
     `eval_maskRoundPoly_maskCols` (the columns compute the sums over the hypercube),
     `exists_mask_of_consistent` (item 2 for masks, `m` generating `M`), `foldRows_s_b` (item 1
     for one fold).
   - Uniformity of the transcript is not stated: with additivity and surjectivity it is part of
     the abstract Lemma 6.5.
   - `maskRoundPoly` plus an explicit claim part (degree 2) can replace `stepPoly`.
3. Done, with the paper's bound `2^k ζ_C`.
   - `ZeroKnowledge/Masking.lean`: `tvDist_masked_le`. Masks `σ` and seeds `r` uniform, answers
     `α σ + c + β r` with `α`, `β` additive. Replacing the mask of the transcript by an
     independent one costs at most the distance of the answers from any simulator. No quotient
     groups and no cardinalities: exchanging the two masks is free when their answers lie in the
     same coset of `range β` (`SameCoset`), and a simulator misses the coset of the mask at least
     as often as two independent masks differ in class. The transcript map needs no structure
     here.
   - `ZeroKnowledge/Sumcheck.lean`: `sumcheckExecution`, `sumcheckSimulator`,
     `sumcheckExecution_hvzk`. The simulator samples its own mask and sends its transcript plus
     `baseRounds`. Lemma 6.2 enters once: the difference of two consistent claim parts is the
     transcript of some mask, so a translation of the simulator's mask matches the honest
     transcript.
   - `View.lean` changed: a simulator makes `n` queries and the verifier's `b` queries are those
     at positions `sel : Fin b → Fin n`. The sumcheck verifier makes none, its simulator `t`.
   - Open in this step: the honest claim part is a parameter `claim` with a consistency
     hypothesis. The explicit degree-2 claim polynomials of Construction 6.4, their consistency
     with `μ · ε`, and `Ψ 0 m [] (s_b σ) = maskTotal …` are not written.
4. Partly done.
   - Theorem 9.12, zero knowledge: `stageExecution_hvzk` in `ZeroKnowledge/Stage.lean`, error
     `2^k ζ_C + (ζ_C' + ζ_ze)`, by `HVZKOn.comp`; fresh output is `stageExecution_eq_fresh`.
     The code switch execution takes any next encoding `enc : N × Rn → …` and a map `toMsg`.
   - Theorem 10.2, the composition argument: `tailExecution_hvzk` in `ZeroKnowledge/Chain.lean`,
     for any chain of fresh-output stages over levels `i`, ending with a last reduction, by
     induction with `HVZKOn.comp_fresh`. `baseExecution_hvzk_fresh` makes the base case a last
     reduction.
   - Not done: the instance of the chain for ZOOK. It needs the concrete `claim`, `stmtOut`,
     `witOut` and `ans` of the sumcheck, the consistency of `claim` with `μ · ε` on valid inputs,
     and `h_valid`: each stage maps valid fresh inputs to valid outputs (completeness of the
     executions). It also needs `IsZKEncoding (maskedEnc Enc)` from `IsZKEncoding.rows`, and
     `zook` to encode with structured masks.
5. Relate the executions to `jointRun` of the scripts.

Then: the legacy model.

## Goals set on 2026-12-23

The owner's three goals, each in its own commits, pushed to `internal` as work lands:

1. Finish zero knowledge (Theorem 10.2 for ZOOK itself).
2. Finish round-by-round knowledge soundness.
3. Make the ZOOK and the WHIR interaction models computable, with CompPoly where polynomials are
   needed. The WHIR folder may be changed for this goal.

The legacy model is out of scope for now. The paper PDF is no longer in the repository (a commit
on `internal` removed it); a copy is in the session scratchpad.

Working notes for the agents are in the session scratchpad under `design/` and `reports/`.

### Decisions

- The honest sumcheck prover becomes the prover of Construction 6.4: its witness is
  `(f, (σ, r))` with the structured encoding `Enc_C_flat'` (`relationPreZK`). Completeness is
  stated for that relation. Soundness and knowledge soundness keep free masks per row
  (`Enc_C_flat`, `relationPre`), as the proof of Lemma 6.6 does.
- The honest round polynomial is explicit: `maskStepPoly` (the round polynomial of the mask
  polynomial, from `maskRoundPoly`) plus `claimStepPoly` (degree 2, four pairings of the halves of
  the form with the halves of the message). `stepPoly` and `Classical.choice` go away, and the
  scripts lose `noncomputable`.
- `codeSwitch_rbrSoundness` takes the honest prover's encoding and the encoding of the output
  language as two parameters.
- Knowledge soundness is proved with the paper's extractors (level D2 of
  `reports/choreo-knowledge-api.md`): bad events bounded for every input and one extraction map
  per script, composed with `rbrKnowledgeSoundnessUsing_bind` and
  `rbrKnowledgeSoundness_repeatUp`. Without a named extractor the unmeasured notion is equivalent
  to soundness, so the extractors are definitions. The two extractors that decode choose the
  decoded witness (`Exists.choose`). A decoder as a parameter with a specification is open.

### Streams

- A-math: `Shared/ClaimPoly.lean`, `Shared/MaskStep.lean` (`design/A-math.md`).
- A-script: scripts, completeness, `codeSwitch_rbrSoundness` (`design/A-script.md`).
- B: knowledge soundness. C: WHIR computability. D: zero knowledge of ZOOK.

### Status on 2026-12-23, morning

- Done and pushed (`9e1c8bff1`): the scripts are computable. `honestStepPoly = maskStepPoly +
  claimStepPoly` replaces `stepPoly`; the honest witness is `(f, (σ, r))` (`MaskedWitness`,
  `Enc_C_flat'`); completeness is for `relationPreZK`.
- Done and pushed (`868ede1bf`): `zookExecution_hvzk`, Theorem 10.2 zero knowledge, in
  `ZeroKnowledge/Protocol.lean`. `ZeroKnowledge/Honest.lean` has the honest transcript
  (`honestRounds`, `foldAll`, `finalClaim`).
- Not done for zero knowledge: the link from the `Execution`s to `Choreo.jointRun`. It needs the
  distribution law for the joint run of `bindPath`, which `Choreo/BindLaws.lean` records as
  intended and missing.
- Next: knowledge soundness, then a runtime test of `zook`, then WHIR computability.

### Status on 2026-12-23, late morning

All three goals have their ZOOK part done and pushed to `internal`:

- Zero knowledge: `zookExecution_hvzk` (`ZeroKnowledge/Protocol.lean`).
- Knowledge soundness: `zook_rbrKnowledgeSoundness` (`Interaction/ProtocolKnowledge.lean`), by
  composition, with the paper's extractor at every step. Files: `Interaction/{Knowledge,
  KnowledgeGlue,SumcheckKnowledge,SumcheckRoundKnowledge,CodeSwitchKnowledge,StageKnowledge,
  BaseKnowledge,ProtocolKnowledge}.lean`, `Shared/{RoundCoreKnowledge,BaseKnowledge}.lean`.
  `unfoldWitness` and `baseWitness` decode by choice (erasure correction on an agreement set).
- Computability: the scripts are plain `def`s; `ArkLibTest/ProofSystem/Zook/Interaction/
  Protocol.lean` runs `zook` with one stage over `ZMod 7` and the sumcheck over 2x2 matrices;
  `Shared/CompPoly.lean` is the bridge to CompPoly at `M = R`.

WHIR computability is being landed from a compiled prototype (`design/C-whir.md`): CompPoly
carriers with `toSpec`, `Spec/Shared` and `Spec/Legacy` untouched.

Open, in order of value:

1. The link from the zero-knowledge `Execution`s to `Choreo.jointRun` (needs the library's
   distribution law for the joint run of `bindPath`).
2. Extraction times (measured knowledge soundness); a decoder as a parameter would make the two
   decoding extractors computable.
3. The soundness theorems could become corollaries of the knowledge theorems; both are proved
   independently today.
4. `Defs.lean` and `SoundnessRelations.lean` fail `lint-style` (headers, indentation); the legacy
   WHIR model has `sorry`s. Neither is from this work.

### Status on 2026-12-23, midday

All three goals are on `internal/Ferinko/newWhir`.

- WHIR computability: `3933830a2`. The seven scripts of `Whir/Spec/Interaction` are `def`s on
  CompPoly carriers (`Carrier.lean`); the languages and relations on carriers are preimages under
  `toSpec`; soundness and completeness are proved again with the same hypotheses and errors.
- A review by four independent readers found no mathematical defect. What it found is fixed in:
  - `990149369`: `zookExecution_hvzk` asks for spare coordinates, privacy and centrality of the
    zero-evaders at the stages `i < N` only, and for zero knowledge of the masked interleaved
    encoding at level `N` (`h_zk_base`), as the paper does with `p_n = 0`. `tailExecution_hvzk`
    takes hypotheses for the stages it uses.
  - `cd2f730aa`: two unused rules removed from `KnowledgeGlue.lean`; the module docstrings say
    what `zook_rbrKnowledgeSoundness` does not certify (no extraction time; a statement of this
    form follows from soundness) and why three helpers are not computed.
  - `565e5e124`: `CFW26` in `blueprint/src/references.bib`, and a `## References` section in each
    file that cites it.
  - `ad4ed1b58`: `ArkLibTest/ProofSystem/Zook/ZeroKnowledge/Protocol.lean` runs `zookExecution`
    and `zookSimulator` on the one-stage fixture. The honest first message matches the value
    computed by hand, and the execution draws the 19 private coins and the 7 challenges of the
    script.
  - `ef92d1c28`: `ZeroKnowledge/View.lean` says how induced queries are recorded.
- The gates of `scripts/validate.sh` were run one by one. Build, `lake test`, the test warning
  budget, the retired-probability and universe sweeps, imports, kernel bypass, docs integrity and
  the knowledge-base lint pass. Three fail, on files that this work did not write: the warning
  budget of `ArkLib/` (3 warnings in `Whir/Spec/Legacy`), `lint-style` (13 in `Zook/Defs.lean`,
  11 in `Zook/SoundnessRelations.lean`, 1 in `Whir/Spec/Legacy`), and the axiom sweep (7
  declarations of the legacy WHIR model depend on `sorryAx`; no other declaration of the 29515
  does, and none uses a non-standard axiom).
- František Silváši pushes to the same branch (`ebcf5c6fa` on 2026-12-23). Fetch and rebase before
  every push.

Left for the owner to decide:

1. No instance of `IsZKEncoding` or `IsPrivateZeroEvader` is proved, and no lemma derives
   `h_zk_base` at `K N = 0` from zero knowledge of `Enc N` with a uniform mask and seed.

### Status on 2026-12-23, afternoon: the citations

The owner asked for the paper citations to be moved to the module docstrings. Done in four
commits on `internal/Ferinko/newWhir`:

- `0f517e12d`: 151 declaration docstrings in 39 files under `Zook/Interaction`, `Zook/Shared`,
  `Zook/ZeroKnowledge` and in the test of the scripts. Each file has a section
  `## Correspondence with [CFW26]` in its module docstring, one bullet per declaration.
- `9ec8ff351`: `Zook/Defs.lean` and `Zook/SoundnessRelations.lean` (František's files, by the
  owner's decision): a module docstring for each, and 16 declaration docstrings that state the
  definition. The `/- ... -/` comments that quote the paper stay.
- `37c26ffc7`: 14 declaration docstrings in six files under `Whir/Spec/Interaction`.
- `ab195365f`: the key `[ACFY24b]` becomes `[ACFY24]` in three files under `Whir/Spec/Shared`
  and `Whir/Spec/Legacy`. `ACFY24` is the entry of the WHIR ePrint paper in `references.bib`, so
  no entry was added (the owner's decision).

Two reviews (one reviewer per group of files, then three for the later parts) found locators that
were imprecise before the move. They are corrected: an item of Lemma 6.6 or 7.4 is an item of a
list in its proof, and the lists of extractors and of error bounds number the steps in opposite
orders; equation (8) is the mask polynomial only; the encoding of `C^{+p}` is Definition 3.25.

Tools for this are in the scratchpad of the session (`cite/scan.py` lists locators outside the
module docstring, `cite/check.py` compares a file with `HEAD`).

Not done, by the owner's decision or for want of one:

- `Whir/Spec/Shared` (4 docstrings) and `Whir/Spec/Legacy` (9 docstrings, 1 comment) still cite
  numbered items or pages outside the module docstring, and their module docstrings have no
  `## References` section. `WHIR_HANDOVER.md` still writes `[ACFY24b]`.
- The comments of `Zook/Defs.lean` and `Zook/SoundnessRelations.lean` still quote the paper.
- There is no page `docs/kb/papers/CFW26.md`.
