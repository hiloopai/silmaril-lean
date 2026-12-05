module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

theorem atom_equation (recur : Read) (addresses state : Object) (atom : addresses.consp = false) :
    evalFold recur addresses state = integer 0 := by
  change (if ofBool (!addresses.consp) = nil then
    (PeripheralClock.readByte addresses.car state).binaryLogior ((recur addresses.cdr state).ash (integer 8))
    else integer 0) = integer 0
  simp [atom, ofBool]

theorem cons_equation (recur : Read) (address tail state : Object) :
    evalFold recur (.cons address tail) state =
      (PeripheralClock.readByte address state).binaryLogior ((recur tail state).ash (integer 8)) := rfl

theorem cons_atom_equation (address tail state : Object) (atom : tail.consp = false) :
    evalAtMostOne (.cons address tail) state = singletonValue address state := by
  have tailZero := atom_equation (fun _ _ => integer 0) tail state atom
  have shiftZero : (integer 0).ash (integer 8) = integer 0 := by decide +kernel
  simp only [evalAtMostOne, cons_equation, tailZero, shiftZero, singletonValue]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead
