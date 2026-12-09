module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Thms
import Silmaril.Logic.ACL2.Standard.Pure.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns

open Standard Object

private def marked : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKED"⟩).get (by decide))

-- Each write records its actual address, value and input state.
private def observe : Calls :=
  ⟨car, cdr, cons marked, fun _ state => state.car,
    fun address value state => .ofList [address, value, state]⟩

example : Source.faultObservations.all (fun (entry, address, marking, result, expected) =>
    decide (faultReturn observe entry address marking result = expected)) = true := by
  decide +kernel

example : Source.finishObservations.all (fun (address, marking, result, expected) =>
    decide (finish observe address marking result = expected)) = true := by
  decide +kernel

#print axioms faultReturn_equation
#print axioms finish_equation
#print axioms Pure.mvNth_native

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns
