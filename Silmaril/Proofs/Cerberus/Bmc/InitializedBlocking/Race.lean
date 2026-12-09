module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
import Silmaril.Cerberus.Bmc.InitializedBlocking.Script.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking.Proofs

open Silmaril.Logic.Smt
open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads
open GenericExtraction.ModelUB PreexecSmt.DecodedUB

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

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
          some ([("race", es)], es.isEmpty) := by
  obtain ⟨hb, loc, hl, hn, hnot⟩ := (append_holds_iff c flags v old next hr display s s' hs ha).mp hm
  let obs := observations c flags
  obtain ⟨loc', hl', hn', _, hrep, hbound, _⟩ := p.extract_decoded v obs s hs next hb display
  have eq : loc' = loc := Option.some.inj (hl'.symm.trans hl)
  subst loc'
  let values := ScalarRfScript.decodeValues (ids p.metadata.preexec).length next
  let m := p.decodedMetadata v obs loc values
  let w := WitnessSmt.decode next hn'
  have hp : WitnessSmt.Passes (m.fixed v) w := hbound.1
  obtain ⟨r, hrun, hcons⟩ := PreexecSmt.checked_of_passes m v (p.decoded_partition v obs loc values) w display hp
  refine ⟨loc, hl, hn', hnot, ?_⟩
  have hread : readout (m.fixed v) next = readout (p.fixed v obs loc) next := rfl
  simpa only [hcons, ite_true, hread] using
    (checked_projection p.metadata.preexec v _ display _ r (agrees m v display hrep) hrun).2

end Silmaril.Cerberus.Bmc.InitializedBlocking.Proofs
