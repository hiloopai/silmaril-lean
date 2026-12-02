module

import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs

example : Source.observations.all (fun (linear, access, state, miss, locals, result) =>
    decide (List.ofFn (inputs access state) = locals ∧ selectResult linear access state miss = result))
    = true := by decide +kernel

#print axioms memberEqual_equation
#print axioms ctr_equation
#print axioms ctrA_equation
#print axioms supervisor_equation
#print axioms supervisorA_equation
#print axioms ctr_of_rejected
#print axioms supervisor_of_rejected
#print axioms n22_equation
#print axioms cr0Fix_equation
#print axioms cr4Fix_equation
#print axioms wpBit_equation
#print axioms smepBit_equation
#print axioms smapBit_equation
#print axioms selectorFix_equation
#print axioms rpl_equation
#print axioms access_equation
#print axioms cpl_equation
#print axioms supervisorBit_equation
#print axioms select_equation
#print axioms Status.AppView.xr_equation
#print axioms ReadIp.n32_equation
#print axioms AddressModeDispatch.visible_equation
#print axioms Standard.Object.partSelectWidthLow_source
#print axioms TranslationKeyInputs.select_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs
