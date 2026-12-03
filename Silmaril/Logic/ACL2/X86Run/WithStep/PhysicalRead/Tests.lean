module

import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Thms
import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead

open Standard Object Status

example : Source.observations.all (fun (address, state, dword, qword) =>
    decide (read32 address state = dword ∧ read64 address state = qword)) = true := by
  decide +kernel

#print axioms read32_equation
#print axioms read64_equation
#print axioms PeripheralClock.readByte_equation
#print axioms PeripheralClock.readByteA_equation
#print axioms AppView.appView_equation
#print axioms loghead_source
#print axioms ash_eq
#print axioms binaryLogior_eq

end Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead
