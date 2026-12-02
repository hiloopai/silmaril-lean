module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch

open Standard Object

theorem visible_equation (segment state : Object) :
    visible segment state = eval Source.visibleFormals Source.visible (by decide) ![segment, state] := rfl

theorem visibleA_equation (segment state : Object) :
    visible segment state = eval Source.visibleAFormals Source.visibleA (by decide) ![segment, state] := rfl

theorem numericEqual_equation (x y : Object) :
    x.equal y = AddressSize.eval Source.numericEqualFormals Source.numericEqual (by decide) ![x, y] :=
  AddressSize.numericEqual_equation x y

/-- The supplied results occupy the selected continuation sites of the pinned body. -/
theorem dispatch_equation (mode segment state wide compatibility : Object) :
    dispatch mode segment state wide compatibility =
      eval Source.dispatchFormals Source.dispatch (by decide) ![mode, segment, state, wide, compatibility] :=
  Proofs.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.dispatch_equation
    mode segment state wide compatibility

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch
