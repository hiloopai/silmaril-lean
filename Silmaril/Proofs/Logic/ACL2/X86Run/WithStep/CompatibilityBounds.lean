module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Check
import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

attribute [local irreducible] Object.loghead Object.binaryAdd Object.mvNth Object.less
  Object.eql Object.equal ReadIp.n32
  Silmaril.Logic.ACL2.X86Run.Status.persistentRead

set_option maxRecDepth 2048 in
theorem bounds_equation (mode segment state : Object) :
    bounds mode segment state = eval Source.boundsFormals Source.bounds (by decide)
      ![mode, segment, state] := by
  let other := if mode.eql (integer 1) = nil then ofList [integer 0, integer 0, integer 0]
    else boundsAtCompatibility segment state
  change (if mode.eql (integer 0) = nil then other else LongModeCandidate.boundsAt64 segment state) =
    (if mode.eql (integer 0) = nil then other else
      LongModeCandidate.eval LongModeCandidate.Source.boundsFormals LongModeCandidate.Source.bounds
        (by decide) ![segment, state])
  exact congrArg (fun wide => if mode.eql (integer 0) = nil then other else wide)
    (LongModeCandidate.boundsAt64_equation segment state)

attribute [local irreducible] bounds boundsAtCompatibility

/-- The common reduction of the checked lambda body under the two signatures. -/
private def continuationResult (result address segment size : Object) : Object :=
  let base := (integer 0).mvNth result
  let lower := (integer 1).mvNth result
  let upper := (integer 2).mvNth result
  let last := address.binaryAdd (size.binaryAdd (integer (-1)))
  if (if (address.less lower).logicalNot = nil then nil else (upper.less last).logicalNot) = nil then
    ofList [ofList [SegmentInterval.limitTag, ofList [segment, address, lower, upper]], integer 0]
  else ofList [nil, ReadIp.n32 (base.binaryAdd address)]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
theorem continue_equation (address segment size state : Object) :
    continueAtCompatibility address segment size state =
      eval Source.continuationFormals Source.continuation (by decide)
        ![integer 1, address, segment, size, state] := by
  have selected : bounds (integer 1) segment state = boundsAtCompatibility segment state := by
    have other : (integer 1).eql (integer 0) = nil := by decide +kernel
    have selected : (integer 1).eql (integer 1) ≠ nil := by decide +kernel
    simp only [bounds, ite_eq_left other, ite_eq_right selected]
  calc
    _ = SegmentInterval.eval SegmentInterval.Source.continuationFormals
          SegmentInterval.Source.continuation (by decide)
          ![boundsAtCompatibility segment state, address, segment, size] :=
      SegmentInterval.finish_equation (boundsAtCompatibility segment state) address segment size
    _ = continuationResult (boundsAtCompatibility segment state) address segment size := rfl
    _ = continuationResult (bounds (integer 1) segment state) address segment size :=
      congrArg (fun result => continuationResult result address segment size) selected.symm
    _ = _ := rfl

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.CompatibilityBounds
