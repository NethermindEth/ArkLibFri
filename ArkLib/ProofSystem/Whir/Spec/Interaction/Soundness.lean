/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Protocol
public import ArkLib.ProofSystem.Whir.Spec.Shared.SumcheckRound

/-! # WHIR: round-by-round soundness -/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Interaction OracleComp LinearMvExtension Polynomial MvPolynomial
open PFunctor FreeM
open scoped NNReal ENNReal

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

section Projections

omit [DecidableEq F] in
/-- The statement of a claim after `k` sumcheck rounds. -/
abbrev roundStatement {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Statement F num_vars degZ degX :=
  x.1.1

omit [DecidableEq F] in
/-- The sumcheck challenges `α` of a claim after `k` sumcheck rounds. -/
abbrev roundChallenges {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Fin k → F :=
  x.1.2

omit [DecidableEq F] in
/-- The word `f` of a claim after `k` sumcheck rounds. -/
abbrev roundWord {k : ℕ}
    (x : SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :
    Fin (2 ^ log_order) → F :=
  x.2

omit [DecidableEq F] in
/-- The statement of a claim. -/
abbrev claimStatement
    (x : Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :
    Statement F num_vars degZ degX :=
  x.1

omit [DecidableEq F] in
/-- The word `f` of a claim. -/
abbrev claimWord
    (x : Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :
    Fin (2 ^ log_order) → F :=
  x.2

end Projections

section Definitions

/-- `Δ(Fold(f, α), CRS[F, L^(2^k), m - k, ŵ(Z, α, ·), σ]) ≤ δ`. -/
def roundLanguage
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0)
    (k : ℕ) :
    Set (SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(
      ProximityGap.iteratedFoldWord domain (roundWord x) k (roundChallenges x),
      ReedSolomon.constrainedCode
        (domain.subdomain k)
        (num_vars - k)
        (Utils.foldWeight (roundStatement x).weightPolynomial.val (roundChallenges x))
        (roundStatement x).target
    ) ≤ δ }

/-- `Δ(f, CRS[F, L, m, ŵ, σ]) ≤ δ`. -/
def language
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0) :
    Set (Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) :=
  { x |
    δᵣ(claimWord x,
      ReedSolomon.constrainedCode domain num_vars (claimStatement x).weightPolynomial.val
        (claimStatement x).target) ≤ δ }

end Definitions

section Challenges

variable [Fintype F] [SampleableType F]

/-- Sumcheck challenge (Theorem 5.2 items 1 and 4, Claim 5.3 of [ACFY24b]). -/
theorem sumcheck_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : ℕ)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_j : j < num_vars)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (h_state : ((statement, α), f) ∉ roundLanguage domain δ j) :
    Pr{let a ← $ᵗ F}[
      h.val.eval 0 + h.val.eval 1 = statement.target ∧
      (({ statement with target := h.val.eval a }, Fin.snoc α a), f) ∈
        roundLanguage domain δ (j + 1)] ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  rw [← Domain.CosetFftDomain.subdomain_subdomain_one] at h_mca h_rate
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun a h_a ↦ ?_)
      (sumcheckRound_mass (domain.subdomain j) (num_vars - j) δ ℓ err (by omega) (by omega)
        h_list h_mca h_rate (Utils.foldWeight statement.weightPolynomial.val α)
        (Utils.foldWeight_degreeOf_le statement.weightPolynomial.2 α) statement.target
        (ProximityGap.iteratedFoldWord domain f j α) h_state h))
  obtain ⟨h_sum, h_a⟩ := h_a
  refine ⟨h_sum, ?_⟩
  change δᵣ(ProximityGap.iteratedFoldWord domain f (j + 1) (Fin.snoc α a),
    ReedSolomon.constrainedCode (domain.subdomain (j + 1)) (num_vars - (j + 1))
      (Utils.foldWeight statement.weightPolynomial.val (Fin.snoc α a)) (h.val.eval a)) ≤ δ at h_a
  rw [ProximityGap.iteratedFoldWord_succ', ← foldWeight_foldWeight,
    ← Domain.CosetFftDomain.subdomain_subdomain_one] at h_a
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h_a
  exact h_a

/-- Out-of-domain sample (Theorem 5.2 item 2, Lemma 4.25 of [ACFY24b]). -/
theorem outOfDomain_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (δ ℓ : ℝ≥0)
    (h_domain : m ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) δ ℓ)
    (f : Fin (2 ^ log_order) → F) :
    Pr{let z ← $ᵗ F}[OodCollision domain m f δ z] ≤
      (outOfDomainError F m ℓ : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  exact prEvent_uniformSample_le_of_mass _ _ (oodCollision_mass domain m δ ℓ h_domain h_list f)

/-- Shift queries and combination randomness (Theorem 5.2 item 3, Claim 5.4 of [ACFY24b]). -/
theorem shift_challenge_spec
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ num_vars) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ log_order') → F)
    (z0 y0 : F)
    (h_state : (statement, f) ∉ language domain δ)
    (h_ood : ¬ OodCollision domain' num_vars g δ' z0) :
    Pr{let c ← $ᵗ ((Fin t → Fin (2 ^ log_order)) × F)}[
      ((nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)), g) ∈
        roundLanguage domain' δ' 0] ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  have : Inhabited F := ⟨0⟩
  refine prEvent_uniformSample_le_of_mass _ _
    (le_trans (uniformMass_mono fun c h_c ↦ ?_)
      (shift_mass domain domain' t δ δ' ℓ h_domain h_list statement.weightPolynomial
        statement.target f g z0 y0 h_state h_ood))
  have h : δᵣ(g, ReedSolomon.constrainedCode (domain'.subdomain 0) num_vars
      (Utils.foldWeight (nextStatement domain statement.weightPolynomial statement.target z0 y0
        c.1 c.2 (fun j ↦ f (c.1 j))).weightPolynomial.val (Fin.elim0 : Fin 0 → F))
      (nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
        (fun j ↦ f (c.1 j))).target) ≤ δ' := h_c
  rwa [Utils.foldWeight_elim0, Domain.CosetFftDomain.subdomain_zero_eq_self] at h

omit [Fintype F] [SampleableType F] in
/-- Final queries (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem final_challenge_spec
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (h_state : (statement, f) ∉ language domain δ) :
    Pr{let rs ← $ᵗ (Fin t → Fin (2 ^ log_order))}[
      finalCheck domain statement.weightPolynomial statement.target f_hat rs
        (fun ℓ ↦ f (rs ℓ))] ≤
      (finalError t δ : ℝ≥0) :=
  prEvent_uniformSample_le_of_mass _ _
    (finalCheck_mass domain δ h_domain statement.weightPolynomial statement.target f f_hat h_state)

end Challenges

section Verifier

/-- On the transcript `(h, a)`, sumcheck round `j` checks `h(0) + h(1) = σ` and outputs the target
`h(a)` and the challenges with `a` appended. -/
@[simp]
theorem eval_sumcheckRound
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (a : F) :
    (sumcheckRound (log_order := log_order) j (statement, α)).eval f ⟨h, a, ⟨⟩⟩ =
      ([⟨"sum", decide (h.val.eval 0 + h.val.eval 1 = statement.target)⟩],
        ({ statement with target := h.val.eval a }, Fin.snoc α a), f) :=
  rfl

/-- `foldOracle` makes no checks and outputs the claim on `Fold(f, α)`. -/
theorem eval_foldOracle
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F) :
    (foldOracle domain k h_domain (statement, α)).eval f ⟨⟩ =
      ([], ⟨statement.target, statement.weightPolynomial.fold α⟩,
        ProximityGap.iteratedFoldWord domain f k α) := by
  rw [← foldAtPointRec_eq_iteratedFoldWord domain f α (by omega)]
  rfl

omit [DecidableEq F] in
/-- On the transcript `(g, z₀, y₀, c)`, the code switch makes no checks and outputs
`nextStatement` with the values of `f` at the shift queries, and the word `g`. -/
theorem eval_codeSwitch
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ log_order') → F)
    (z0 y0 : F)
    (c : (Fin t → Fin (2 ^ log_order)) × F) :
    (codeSwitch domain domain' t statement).eval f ⟨g, z0, y0, c, ⟨⟩⟩ =
      ([],
        (nextStatement domain statement.weightPolynomial statement.target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j)), Fin.elim0),
        g) := by
  simp only [codeSwitch, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

/-- On the transcript `(f̂, rs)`, the final round makes the one check `finalCheck` on the values
of `f` at the final queries. -/
theorem eval_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ)
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (rs : Fin t → Fin (2 ^ log_order)) :
    ((finalRound domain t statement).eval f ⟨f_hat, rs, ⟨⟩⟩).1 =
      [⟨"final", decide (finalCheck domain statement.weightPolynomial statement.target f_hat rs
        (fun ℓ ↦ f (rs ℓ)))⟩] := by
  simp only [finalRound, withInputOracles, Choreo.eval, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, List.append_nil]
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  rfl

end Verifier

section Rounds

variable [Fintype F] [SampleableType F]

/-- The errors of the code switch: `ε^out` at the out-of-domain sample and `ε^shift` at the shift
queries. -/
noncomputable def codeSwitchError (log_order log_order' t m : ℕ) (δ ℓ : ℝ≥0) :
    ChallengeNode oracleRoles (codeSwitchProtocolSpec F log_order log_order' t) → ℝ≥0∞
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (outOfDomainError F m ℓ : ℝ≥0)
  | _ => (shiftError F t δ ℓ : ℝ≥0)

/-- Round-by-round soundness of sumcheck round `j` (Theorem 5.2 items 1 and 4 of [ACFY24b]). -/
theorem sumcheckRound_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (oracleVerifier
      (sumcheckRound (degZ := degZ) (degX := degX) (log_order := log_order) j)).rbrSoundness
      (roundLanguage domain δ j) (roundLanguage domain δ (j + 1))
      (fun _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun h ↦ .oracleChallenge
      (fun a ↦ h.val.eval 0 + h.val.eval 1 = (roundStatement x).target ∧
        (({ roundStatement x with target := h.val.eval a }, Fin.snoc (roundChallenges x) a),
          roundWord x) ∈
          roundLanguage domain δ (j + 1))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro h
      exact ⟨sumcheck_challenge_spec domain j δ ℓ err h_domain (by omega) h_list h_mca
        h_rate (roundStatement x) (roundChallenges x) (roundWord x) h h_x, fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks h_out ↦ ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨h, a, ⟨⟩⟩ := tr
  rw [eval_sumcheckRound] at h_checks h_out
  exact Or.inl ⟨by simpa using h_checks _ List.mem_cons_self, h_out⟩

omit [Fintype F] [SampleableType F] in
/-- Round-by-round soundness of `foldOracle`, which has no challenge. -/
theorem foldOracle_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order) :
    (oracleVerifier (foldOracle (degZ := degZ) (degX := degX) domain k h_domain)).rbrSoundness
      (roundLanguage domain δ k) (language (domain.subdomain k) δ)
      (fun _ ↦ 0) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _ (fun _ ↦ .done)
    (fun _ _ ↦ trivial) fun x h_x tr _ h_out ↦ h_x ?_
  obtain ⟨⟨statement, α⟩, f⟩ := x
  obtain ⟨⟩ := tr
  rw [eval_foldOracle domain k h_domain] at h_out
  exact h_out

/-- Round-by-round soundness of the code switch (Theorem 5.2 items 2 and 3 of [ACFY24b]). -/
theorem codeSwitch_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars ≤ log_order')
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ num_vars) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ) :
    (oracleVerifier
      (codeSwitch (num_vars := num_vars) (degZ := degZ) (degX := degX) domain domain'
        t)).rbrSoundness
      (language domain δ) (roundLanguage domain' δ' 0)
      (codeSwitchError log_order log_order' t num_vars δ ℓ) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .oracle fun g ↦ .oracleChallenge
      (fun z0 ↦ OodCollision domain' num_vars g δ' z0)
      fun z0 ↦ .message fun y0 ↦ .oracleChallenge
        (fun c ↦
          ((nextStatement domain (claimStatement x).weightPolynomial (claimStatement x).target
              z0 y0 c.1 c.2 (fun j ↦ claimWord x (c.1 j)),
            (Fin.elim0 : Fin 0 → F)), g) ∈ roundLanguage domain' δ' 0)
        fun _ ↦ .done)
    (fun x h_x ↦ by
      intro g
      refine ⟨outOfDomain_challenge_spec domain' num_vars δ' ℓ h_domain' h_list g,
        fun z0 h_ood ↦ ?_⟩
      intro y0
      exact ⟨shift_challenge_spec domain domain' t δ δ' ℓ h_domain h_list
        (claimStatement x) (claimWord x) g z0 y0 h_x h_ood, fun _ _ ↦ trivial⟩)
    fun x _ tr _ h_out ↦ ?_
  obtain ⟨statement, f⟩ := x
  obtain ⟨g, z0, y0, c, ⟨⟩⟩ := tr
  rw [eval_codeSwitch domain domain' t] at h_out
  exact Or.inr (Or.inl h_out)

omit [Fintype F] [SampleableType F] in
/-- Round-by-round soundness of the final round (Theorem 5.2 item 5 of [ACFY24b]). -/
theorem finalRound_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (t : ℕ)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order) :
    (oracleVerifier
      (finalRound (num_vars := num_vars) (degZ := degZ) (degX := degX) domain t)).rbrSoundness
      (language domain δ) Set.univ
      (fun _ ↦ (finalError t δ : ℝ≥0)) := by
  refine oracleVerifier_rbrSoundnessUsing_of_badEvents _ _ _ _ _
    (fun x ↦ .message fun f_hat ↦ .oracleChallenge
      (fun rs ↦ finalCheck domain (claimStatement x).weightPolynomial (claimStatement x).target
        f_hat rs (fun ℓ ↦ claimWord x (rs ℓ)))
      fun _ ↦ .done)
    (fun x h_x ↦ by
      intro f_hat
      exact ⟨final_challenge_spec domain t δ h_domain (claimStatement x) (claimWord x) f_hat h_x,
        fun _ _ ↦ trivial⟩)
    fun x _ tr h_checks _ ↦ ?_
  obtain ⟨statement, f⟩ := x
  obtain ⟨f_hat, rs, ⟨⟩⟩ := tr
  rw [eval_finalRound domain t] at h_checks
  exact Or.inl (by simpa using h_checks _ List.mem_cons_self)

end Rounds

section Protocol

variable [Fintype F] [SampleableType F]

variable (F degZ degX) in
/-- The errors of a WHIR iteration. -/
noncomputable def iterationError (log_order log_order' k t m : ℕ) (δ ℓ err ℓ' : ℝ≥0) :
    ChallengeNode oracleRoles (iterationProtocolSpec F log_order degZ degX log_order' k t) →
      ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (codeSwitchError (log_order - k) log_order' t m δ ℓ')

variable (F degZ degX) in
/-- The errors of the last WHIR iteration. -/
noncomputable def lastIterationError (log_order m k t : ℕ) (δ ℓ err : ℝ≥0) :
    ChallengeNode oracleRoles (lastIterationProtocolSpec F log_order degZ degX m k t) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) k _ (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (fun _ ↦ (finalError t δ : ℝ≥0))

variable (degZ degX) in
/-- The errors of WHIR. -/
noncomputable def whirError (params : FoldingParams num_vars) (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0) :
    ChallengeNode oracleRoles (whirProtocolSpec degZ degX params domains) → ℝ≥0∞ :=
  repeatNodes (M := fun _ ↦ ℝ≥0∞) params.num_whir_rounds _
    (fun i ↦
      iterationError F degZ degX (domains.log_order i) (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (lastIterationError F degZ degX
      (domains.log_order params.num_whir_rounds)
      (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_sumcheck_rounds params.num_whir_rounds)
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds))

/-- Round-by-round soundness of a WHIR iteration. -/
theorem iteration_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ ℓ' err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_domain' : num_vars - k ≤ log_order')
    (h_list : ∀ j : Fin k, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j : Fin k, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j : Fin k, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (h_list' : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ (num_vars - k)) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ') :
    (oracleVerifier
      (iteration (degZ := degZ) (degX := degX) domain domain' k t h_domain)).rbrSoundness
      (roundLanguage domain δ 0) (roundLanguage domain' δ' 0)
      (iterationError F degZ degX log_order log_order' k t (num_vars - k) δ ℓ err ℓ') :=
  rbrSoundness_repeatUp
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ Witness F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x)
    (fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦
      codeSwitch (domain.subdomain k) domain' t y)
    (roundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := codeSwitchError (log_order - k) log_order' t (num_vars - k) δ ℓ')
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (rbrSoundnessUsing_bind _ _ (foldOracle_rbrSoundness domain k δ h_domain)
      (codeSwitch_rbrSoundness (domain.subdomain k) domain' t δ δ' ℓ' (by omega) h_domain'
        h_list'))

/-- Round-by-round soundness of the last WHIR iteration. -/
theorem lastIteration_rbrSoundness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j : Fin k, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j : Fin k, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j : Fin k, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (oracleVerifier (lastIteration (degZ := degZ) (degX := degX) domain k t h_domain)).rbrSoundness
      (roundLanguage domain δ 0) Set.univ
      (lastIterationError F degZ degX log_order num_vars k t δ ℓ err) :=
  rbrSoundness_repeatUp
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ Witness F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (fun j x ↦ sumcheckRound j x)
    (fun x ↦ (foldOracle domain k h_domain x).bind fun y ↦ finalRound (domain.subdomain k) t y)
    (roundLanguage domain δ) (fun _ _ ↦ (sumcheckError F degZ degX ℓ err : ℝ≥0))
    (εTail := fun _ ↦ (finalError t δ : ℝ≥0))
    (fun j ↦ sumcheckRound_rbrSoundness domain j δ ℓ err h_domain (h_list j) (h_mca j)
      (h_rate j))
    (rbrSoundnessUsing_bind _ _ (foldOracle_rbrSoundness domain k δ h_domain)
      (finalRound_rbrSoundness (domain.subdomain k) t δ (by omega)))

/-- Round-by-round soundness of WHIR (Theorem 5.2 of [ACFY24b]). -/
theorem whir_rbrSoundness
    [NeZero degZ] [NeZero degX]
    (params : FoldingParams num_vars)
    (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0)
    (h_list : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      Code.IsListDecodable
        (ReedSolomon.code
          ((domains.domain i).subdomain j : Fin (2 ^ (domains.log_order i - j)) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - j)) :
          Set (Fin (2 ^ (domains.log_order i - j)) → F))
        (δ i) (ℓ i))
    (h_mca : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.code
          ((domains.domain i).subdomain (j + 1) :
            Fin (2 ^ (domains.log_order i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1))))
        (δ i) ≤ err i)
    (h_rate : ∀ i ≤ params.num_whir_rounds, ∀ j < params.num_sumcheck_rounds i,
      δ i < 1 - (LinearCode.rate
        (ReedSolomon.code
          ((domains.domain i).subdomain (j + 1) :
            Fin (2 ^ (domains.log_order i - (j + 1))) ↪ F)
          (2 ^ (numVarsRec num_vars params.num_sumcheck_rounds i - (j + 1)))) : ℝ≥0))
    (h_list' : ∀ i < params.num_whir_rounds,
      Code.IsListDecodable
        (ReedSolomon.code
          (domains.domain (i + 1) : Fin (2 ^ domains.log_order (i + 1)) ↪ F)
          (2 ^ numVarsRec num_vars params.num_sumcheck_rounds (i + 1)) :
          Set (Fin (2 ^ domains.log_order (i + 1)) → F))
        (δ (i + 1)) (ℓ (i + 1))) :
    (oracleVerifier (whir (degZ := degZ) (degX := degX) params domains)).rbrSoundness
      (roundLanguage (domains.domain 0) (δ 0) 0) Set.univ
      (whirError degZ degX params domains δ ℓ err) :=
  rbrSoundness_repeatUp
    (T := fun i ↦
      SumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (domains.log_order i)).bundle)
    (W := fun i ↦ Witness F (numVarsRec num_vars params.num_sumcheck_rounds i))
    (p := fun i ↦
      iterationProtocolSpec F (domains.log_order i) degZ degX (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (fun i x ↦
      iteration (domains.domain i) (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (domains.numVarsRec_le i) x)
    (fun x ↦
      lastIteration (domains.domain params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        (params.num_queries params.num_whir_rounds) (domains.numVarsRec_le _) x)
    (fun i ↦ roundLanguage (domains.domain i) (δ i) 0)
    (fun i ↦
      iterationError F degZ degX (domains.log_order i) (domains.log_order (i + 1))
        (params.num_sumcheck_rounds i) (params.num_queries i)
        (numVarsRec num_vars params.num_sumcheck_rounds (i + 1))
        (δ i) (ℓ i) (err i) (ℓ (i + 1)))
    (fun i ↦
      iteration_rbrSoundness (domains.domain i) (domains.domain (i + 1))
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) (δ i) (δ (i + 1)) (ℓ i) (ℓ (i + 1)) (err i)
        (domains.numVarsRec_le i) (domains.numVarsRec_le (i + 1))
        (fun j ↦ h_list i i.isLt.le j j.isLt) (fun j ↦ h_mca i i.isLt.le j j.isLt)
        (fun j ↦ h_rate i i.isLt.le j j.isLt)
        (h_list' i i.isLt))
    (lastIteration_rbrSoundness
      (domains.domain params.num_whir_rounds)
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
      (params.num_queries params.num_whir_rounds)
      (δ params.num_whir_rounds) (ℓ params.num_whir_rounds) (err params.num_whir_rounds)
      (domains.numVarsRec_le _)
      (fun j ↦ h_list _ le_rfl j j.isLt) (fun j ↦ h_mca _ le_rfl j j.isLt)
      (fun j ↦ h_rate _ le_rfl j j.isLt))

end Protocol

end Spec

end Whir

end
