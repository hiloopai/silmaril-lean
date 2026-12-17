module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission

open Standard Object

theorem descriptorR_equation (attributes : Object) :
    descriptorR attributes = eval Source.descriptorRFormals Source.descriptorR (by decide)
      (fun _ => attributes) := rfl

theorem descriptorFix_equation (attributes : Object) :
    loghead (integer 16) attributes =
      eval Source.descriptorFixFormals Source.descriptorFix (by decide) (fun _ => attributes) := rfl

theorem numericNotEqual_equation (x y : Object) :
    (x.equal y).logicalNot =
      eval Source.numericNotEqualFormals Source.numericNotEqual (by decide) ![x, y] := rfl

theorem denied_equation (mode segment access state : Object) :
    denied mode segment access state =
      eval Source.deniedFormals Source.denied (by decide) ![mode, segment, access, state] := rfl

theorem guarded_equation (mode address segment access state continuation : Object) :
    guarded mode address segment access state continuation =
      eval Source.guardedFormals Source.guarded (by decide)
        ![mode, address, segment, access, state, continuation] := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadPermission
