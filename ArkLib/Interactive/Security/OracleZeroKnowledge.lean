/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Run
public import ArkLib.Interactive.Choreo.VerifierTrace
public import ArkLib.Interactive.Security.Extractor

/-! # The view of the honest verifier of an oracle script

The view of the verifier of an oracle script in an honest run: the transcript with a marker in
place of each oracle message, and the log of the verifier's queries to the input oracles and to
the oracle messages. This is what a zero-knowledge simulator must produce.
`Security/ZeroKnowledge.lean` has the same notion for reductions without oracles.

The view is defined from `OracleVerifier.runWithLog`, which runs the verifier that the framework
compiles from the script. It is a function of the transcript of the honest run
(`honestView_eq_scriptRun`): the log is `verifierLog`, and `verifierLog_eq_traceOn` computes it
from the compiled verifier program by `VerifierComp.traceOn`.

## Main definitions

* `OracleView`: a view of the verifier with a log of its queries.
* `Choreo.honestView`: the view of the honest verifier of a script in a run with its honest
  prover.
* `Choreo.verifierLog`: the log of the queries of the script's verifier on a transcript.

## Main statements

* `Choreo.honestView_eq_scriptRun`: the honest view is computed from the honest run.
* `Choreo.verifierLog_eq_traceOn`: the log of the verifier is the trace of its compiled program.
-/

@[expose] public section

namespace Interactive

open Interaction OracleComp OracleSpec

open Choreo

variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}

/-- The honest verifier's view of an oracle protocol. -/
abbrev OracleView (In : OracleBundle) (p : OracleProtocolSpec) : Type :=
  (v : ViewTranscript p) × QueryLog (pathBundle In p v.path).spec

namespace Choreo

/-- The view of the honest verifier in a run of the script with its honest prover. -/
def honestView [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) : ProbComp (OracleView In p) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw p))
    ((fun r ↦ (⟨toView p r.1.1, r.2⟩ : OracleView In p)) <$>
      (oracleVerifier s).runWithLog stmt d ((oracleReduction s).prover stmt d w))


/-- The log of the queries of the script's verifier on a transcript. -/
def verifierLog (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (tr : OracleTranscript p) :
    QueryLog (pathBundle In p (toView p tr).path).spec :=
  ((simulateQ ((pathBundle In p (toView p tr).path).answer (d, viewMessages p tr)).withLogging
    ((oracleVerifier s).verify stmt (toView p tr)).run).run).2

/-- The honest view is computed from the joint run. -/
theorem honestView_eq [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) :
    honestView s stmt d w =
      (fun o ↦ (⟨toView p o.1, verifierLog s stmt d o.1⟩ : OracleView In p)) <$>
        simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw p))
          (jointRun s stmt d w) := by
  unfold honestView jointRun
  rw [OracleVerifier.runWithLog_eq, ← run_toProverStrategy_eq_jointRunAux (s stmt) w d true]
  simp only [map_bind, simulateQ_bind, simulateQ_map]
  rfl


variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}

/-- The honest view is computed from the honest run of the script. -/
theorem honestView_eq_scriptRun [HasUniformChallenges p]
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (w : P) :
    honestView s stmt d w =
      (fun r ↦ (⟨toView p r.1, verifierLog s stmt d r.1⟩ : OracleView In p)) <$>
        scriptRun s stmt d w := by
  rw [honestView_eq]
  have h := map_drawnRunAux_core (s stmt) (uniformDraw p) w d true
  have h₂ := congrArg (Functor.map (fun r : OracleTranscript p × _ ↦
    (⟨toView p r.1, verifierLog s stmt d r.1⟩ : OracleView In p))) h
  simp only [Functor.map_map] at h₂
  exact h₂

/-- The log of the verifier is the trace of its compiled program. -/
theorem verifierLog_eq_traceOn
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (d : In.Data) (tr : OracleTranscript p) :
    verifierLog s stmt d tr =
      VerifierComp.traceOn (FullB := pathBundle In p (toView p tr).path)
        (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
        (d, viewMessages p tr)
        ((s stmt).toPublic.compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _)) := by
  unfold verifierLog
  exact congrArg Prod.snd (VerifierComp.loggedRun_run
    (FullB := pathBundle In p (toView p tr).path)
    (c := .base (pathBundle In p (toView p tr).path)) (OracleMap.id _)
    (d, viewMessages p tr) _)

end Choreo

end Interactive
