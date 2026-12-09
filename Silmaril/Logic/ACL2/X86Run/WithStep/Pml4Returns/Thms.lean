module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns

open Standard Object

attribute [local irreducible] mvNth equal

theorem faultReturn_equation (calls : Calls) (entry address marking result : Object) :
    faultReturn calls entry address marking result =
      eval calls Source.faultFormals Source.fault (by rfl) ![entry, address, marking, result] := rfl

theorem finish_equation (calls : Calls) (address marking result : Object) :
    finish calls address marking result =
      eval calls Source.finishFormals Source.finish (by rfl) ![address, marking, result] := rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns
