module

import Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Thms

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter

example : Source.observations.all (fun (value, state, fixed, result) =>
    decide (fix value = fixed ∧ write value state = result)) = true := by decide +kernel

#print axioms fix_equation
#print axioms selectedFix_equation
#print axioms writeA_equation
#print axioms write_equation
#print axioms write_of_rejected_value
#print axioms Tlb.tlbP_native
#print axioms InhibitWriter.xw_equation
#print axioms InhibitWriter.setRecord_equation

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter
