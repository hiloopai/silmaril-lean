module

import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Thms
import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs

open Standard Object

private def keywordRead : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide))

example : Source.observations.all (fun (linear, state, miss, address, ac, nxe, page, result) =>
    decide (fixAddress linear = address ∧ acBit (rflags state) = ac ∧ nxeBit (efer state) = nxe ∧
      vpn address = page ∧
      selectResult linear ![integer 1, integer 0, integer 0, integer 0, keywordRead, integer 0]
        state miss = result)) = true := by decide +kernel

#print axioms rflags_equation
#print axioms rflagsA_equation
#print axioms rflags_of_rejected
#print axioms rflagsFix_equation
#print axioms acBit_equation
#print axioms nxeBit_equation
#print axioms address_equation
#print axioms efer_equation
#print axioms ac_equation
#print axioms nxe_equation
#print axioms vpn_equation
#print axioms select_equation
#print axioms Status.AppView.xr_equation
#print axioms OperationMode.msr_equation
#print axioms OperationMode.n12_equation
#print axioms OperationMode.eferFix_equation
#print axioms Status.Rip.logext_equation
#print axioms Standard.Object.partSelectWidthLow_source
#print axioms CacheKeyBinder.select_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs
