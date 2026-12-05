module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Thms
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

open Standard Object

example : Source.observations.all (fun (linear, base, state, rawAddress, fixedLinear, fixedBase, result) =>
    decide (entryAddress linear base = rawAddress ∧
      TranslationKeyInputs.fixAddress linear = fixedLinear ∧ fixBase base = fixedBase ∧
      readEntry cons linear base state = result)) = true := by
  decide +kernel

#print axioms address_equation
#print axioms fixBase_equation
#print axioms read_equation
#print axioms TranslationKeyInputs.address_equation
#print axioms Standard.Object.partSelectLowHigh_source
#print axioms PackedSetters.partInstall_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress
