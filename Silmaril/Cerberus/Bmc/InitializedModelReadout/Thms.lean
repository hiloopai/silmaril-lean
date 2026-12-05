module

public import Silmaril.Cerberus.Bmc.InitializedModelReadout.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedModelReadout.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedModelReadout

open Core CoreAdapter CoreVariadic Preexec Core.Dynamics
open InitializedGuardReadout (Collects ordinaryIds Trace Visit)
open InitializedPointers (Projection TargetInt)
open InitializedThreads (Flags observations script)
open Silmaril.Logic.Smt

variable {σ a : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
  {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
  {p : InitializedCandidate.Profile σ param input keys e}

/-- Every selected motif has a checked finite copy pair at its source paths.
Its actual RHS evaluates after matching the decoded read integer, which is
also the store payload and, for initializer RF, the pinned initial integer. -/
theorem motifs_agree (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length)
    (h : p.Bounded v obs loc w values) : MotifsAgree p v (p.fixed v obs loc).active w values :=
  Proofs.Cerberus.Bmc.InitializedModelReadout.motifs_agree p v obs loc w values h

/-- At a selected checked motif, identify the unique two visits and finite
vertices by their actual child IDs. The store's recorded environment is the
result match from the load's recorded scope, using only the decoded cells;
the actual Core RHS evaluates there to the shared integer. `extract_readout`
provides the bounded decoded values and the ID derivation for the very same
satisfying model; `Trace.of_collects` retains its environments. -/
theorem motif_operands (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length)
    (hb : p.Bounded v obs loc w values) {file : Program} {fuel : Nat} {env : Env} {rows : List (Visit a)}
    (ht : Trace file fuel (cells p (p.fixed v obs loc).active values) env [] e rows)
    (hids : rows.map (fun row => pathId row.1.1) = ordinaryIds p v)
    {q : Path} {pann : List Annot} {binder : Sym} {x y : E Codec.wireModel a}
    (hs : (q, .mk pann (.base (some binder, .loaded .integer)), x, y) ∈ DirectScalarCandidate.sequenceSites [] e)
    (hsel : pathId (child q 1) ∈ ordinaryIds p v) :
    Nonempty (MotifOperands p (p.fixed v obs loc).active w values file rows q
      (.mk pann (.base (some binder, .loaded .integer))) x y) :=
  Proofs.Cerberus.Bmc.InitializedModelReadout.motif_operands p v obs loc w values hb ht hids hs hsel

/-- Read out selected Core guards and match each selected motif using only
cells from the very model consumed by the initialized report extractor.
Report rows use the original visibility filter; the lexical readout is of
all ordinary active IDs, not only visible rows. No memory step is claimed. -/
theorem extract_readout {env : Env} {t : TargetInt} (c : Projection p (InitializedPointerEnv.snapshot env) t)
    (flags : Flags p) (v : σ) (s : Script) (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ)
    (display : Bool) (file : Program) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ)
        (view : GenericExtraction.ExecutionView) (enriched : List InitializedReport.Row),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues _ ρ
        let obs := observations c flags
        let x := p.fixed v obs loc
        let candidate := (p.decodedMetadata v obs loc values).candidate w
        WitnessSmt.Represents ρ w ∧ p.Bounded v obs loc w values ∧
          GenericExtraction.extract p.metadata.preexec v candidate display = .ok (.execution view) ∧
          InitializedReport.decodeRows c flags v ρ hr display = some enriched ∧
          enriched.map InitializedReport.Row.erase = view.preexec.actions ∧
          MotifsAgree p v x.active w values ∧
          (∃ n, ∀ fuel, n ≤ fuel → Collects file fuel (cells p x.active values) env [] e (ordinaryIds p v)) ∧
          enriched.map InitializedReport.Row.erase = GenericExtraction.projectedActions p.metadata.preexec v candidate display ∧
          ∀ row ∈ enriched, row.erase.id ∈ ordinaryIds p v :=
  Proofs.Cerberus.Bmc.InitializedModelReadout.extract_readout c flags v s hs ρ hm display file

end Silmaril.Cerberus.Bmc.InitializedModelReadout
