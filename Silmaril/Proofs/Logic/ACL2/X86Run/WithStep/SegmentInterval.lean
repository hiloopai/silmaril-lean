module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SegmentInterval

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval
open Silmaril.Logic.ACL2.X86Run.WithStep

attribute [local irreducible] Object.binaryAdd Object.less ReadIp.n32

set_option maxHeartbeats 400000 in
theorem finish_equation (bounds address segment size : Object) :
    finish bounds address segment size =
      eval Source.continuationFormals Source.continuation (by decide) ![bounds, address, segment, size] := by
  let base := (integer 0).mvNth bounds
  let lower := (integer 1).mvNth bounds
  let upper := (integer 2).mvNth bounds
  let last := address.binaryAdd (size.binaryAdd (integer (-1)))
  change finish bounds address segment size =
    if (if (address.less lower).logicalNot = nil then nil else (upper.less last).logicalNot) = nil then
      ofList [ofList [limitTag, ofList [segment, address, lower, upper]], integer 0]
    else ofList [nil, ReadIp.n32 (base.binaryAdd address)]
  by_cases starts : address.less lower = nil <;> by_cases ends : upper.less last = nil <;>
    simp [finish, contains, logicalNot, Object.equal, ofBool, base, lower, upper, last, starts, ends]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SegmentInterval
