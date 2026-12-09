module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralTTY.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralTTY

open Silmaril.Logic.ACL2 Standard Object
open X86Run.Status.PeripheralTTY

theorem read_equation (state : Object) :
    read state = eval Source.readFormals Source.read (by decide) (fun _ => state) := by
  change read state =
    if (input state).logicalNot = nil then
      .ofList [(input state).car, setBuffer inputKey (input state).cdr state]
    else .ofList [nil, state]
  by_cases h : input state = nil <;> simp [X86Run.Status.PeripheralTTY.read, logicalNot, equal, ofBool, h]

theorem bufferFix_equation (value : Object) :
    bufferFix value = eval Source.bufferFixFormals Source.bufferFix (by decide) (fun _ => value) := by
  change bufferFix value = if ofBool (X86Run.Status.ttyBufferP value) = nil then nil else value
  cases h : X86Run.Status.ttyBufferP value <;> simp [bufferFix, h, ofBool]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralTTY
