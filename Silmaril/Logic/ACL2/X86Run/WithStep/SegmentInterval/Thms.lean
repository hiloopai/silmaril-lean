module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SegmentInterval
import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval

open Standard Object

theorem narrow_equation (value : Object) :
    ReadIp.n32 value =
      eval Source.narrowFormals Source.narrow (by decide) (fun _ => value) := rfl

theorem finish_equation (bounds address segment size : Object) :
    finish bounds address segment size =
      eval Source.continuationFormals Source.continuation (by decide) ![bounds, address, segment, size] :=
  Proofs.Logic.ACL2.X86Run.WithStep.SegmentInterval.finish_equation bounds address segment size

theorem finish_of_contains (bounds address segment size : Object)
    (h : contains ((integer 1).mvNth bounds) ((integer 2).mvNth bounds) address size = true) :
    finish bounds address segment size =
      ofList [nil, integer ((((integer 0).mvNth bounds).binaryAdd address).integerFix % 4294967296)] := by
  simp [finish, h, ReadIp.n32_mod]

end Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval
