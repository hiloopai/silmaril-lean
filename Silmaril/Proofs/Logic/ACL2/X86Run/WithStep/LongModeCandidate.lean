module

public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.LongModeCandidate

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate

attribute [local irreducible] Object.binaryAdd signed64 Timestamp.narrow OperationMode.msr

private theorem gs_ne_fs : integer 5 ≠ integer 4 := by decide

set_option maxHeartbeats 400000 in
theorem candidateFromBounds_equation (effective segment bounds : Object) :
    candidateFromBounds effective segment bounds =
      eval Source.candidateFormals Source.candidate (by decide) ![effective, segment, bounds] := by
  change candidateFromBounds effective segment bounds =
    if (if segment.eql (integer 4) = nil then segment.eql (integer 5)
        else segment.eql (integer 4)) = nil then effective
    else signed64 (((integer 0).mvNth bounds).binaryAdd (Timestamp.narrow effective))
  by_cases fs : segment = integer 4 <;> by_cases gs : segment = integer 5 <;>
    simp [candidateFromBounds, eql, Object.equal, ofBool, fs, gs, gs_ne_fs]

theorem boundsAt64_equation (segment state : Object) :
    boundsAt64 segment state = eval Source.boundsFormals Source.bounds (by decide) ![segment, state] := by
  change boundsAt64 segment state =
    if segment.eql (integer 4) = nil then
      if segment.eql (integer 5) = nil then ofList [integer 0, integer 0, integer 0]
      else ofList [OperationMode.msr (integer 2) state, integer 0, integer 0]
    else ofList [OperationMode.msr (integer 1) state, integer 0, integer 0]
  by_cases fs : segment = integer 4 <;> by_cases gs : segment = integer 5 <;>
    simp [boundsAt64, eql, Object.equal, ofBool, fs, gs, gs_ne_fs]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.LongModeCandidate
