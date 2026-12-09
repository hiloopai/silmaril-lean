module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Thms
import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Thms
import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Thms
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking

open Standard Status

example : Source.fieldObservations.all (fun (bit, entry, p, a, pField, aField, set, update) =>
    decide (present entry = p ∧ accessed entry = a ∧ present entry = pField ∧ accessed entry = aField ∧
      setAccessed entry = set ∧ setField bit entry = update)) = true := by decide +kernel

example : Source.writeObservations.all (fun (address, entry, state, updated) =>
    decide (write address entry state = updated)) = true := by decide +kernel

#print axioms presentField_equation
#print axioms accessedField_equation
#print axioms setField_equation
#print axioms present_equation
#print axioms accessed_equation
#print axioms setAccessed_equation
#print axioms write_source_equation
#print axioms Pml4EntryFields.fixTable_equation
#print axioms TlbKey.bitFix_equation
#print axioms PackedSetters.partInstall_equation
#print axioms PeripheralWrite.write64_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking
