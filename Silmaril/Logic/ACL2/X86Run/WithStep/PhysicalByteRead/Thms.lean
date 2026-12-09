module

public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead

open Standard Object Status

/-- The logical ENDP base case returns zero on every atomic address object. -/
theorem atom_equation (recur : Read) (addresses state : Object) (atom : addresses.consp = false) :
    evalFold recur addresses state = integer 0 :=
  Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.atom_equation recur addresses state atom

theorem cons_equation (recur : Read) (address tail state : Object) :
    evalFold recur (.cons address tail) state =
      (PeripheralClock.readByte address state).binaryLogior ((recur tail state).ash (integer 8)) :=
  Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.cons_equation recur address tail state

/-- An atomic tail discharges the recursive read, including off-guard dotted lists. -/
theorem cons_atom_equation (address tail state : Object) (atom : tail.consp = false) :
    evalAtMostOne (.cons address tail) state = singletonValue address state :=
  Proofs.Logic.ACL2.X86Run.WithStep.PhysicalByteRead.cons_atom_equation address tail state atom

theorem singleton_equation (address state : Object) :
    evalAtMostOne (ofList [address]) state = singletonValue address state :=
  cons_atom_equation address nil state rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalByteRead
