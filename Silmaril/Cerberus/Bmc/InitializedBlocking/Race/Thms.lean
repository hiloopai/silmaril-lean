module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking.Race

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking

open Silmaril.Logic.Smt
open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads
open GenericExtraction.ModelUB PreexecSmt.DecodedUB

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- One actual appended blocker: a satisfying successor loses an old positive
observation and yields a report whose race fields are read from that same
successor model. Race freedom is not a blocker literal or a premise. -/
theorem extract_survivor_race (c : Projection p env t) (flags : Flags p) (v : σ) (old next : Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length old) (display : Bool) (s s' : Script)
    (hs : script c v flags = some s) (ha : append c flags v old hr display = some s') (hm : s'.Holds next) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hn : @WitnessSmt.InRange (ids p.metadata.preexec).length next),
        let w := WitnessSmt.decode next hn
        let obs := observations c flags
        let m := p.decodedMetadata v obs loc (ScalarRfScript.decodeValues _ next)
        let es := edges p.metadata.preexec (m.candidate w) display (readout (p.fixed v obs loc) next)
        ¬ Retains (fixedFootprint c flags v loc (WitnessSmt.decode old hr) display)
          (fixedFootprint c flags v loc w display) ∧
        ubView (GenericExtraction.extract p.metadata.preexec v (m.candidate w) display) =
          some ([("race", es)], es.isEmpty) :=
  Proofs.extract_survivor_race c flags v old next hr display s s' hs ha hm

end Silmaril.Cerberus.Bmc.InitializedBlocking
