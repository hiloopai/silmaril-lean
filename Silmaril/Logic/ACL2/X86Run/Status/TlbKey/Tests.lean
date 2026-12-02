module

import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Thms
import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.Pure.Thms

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey

example : Source.observations.all (fun (fields, key, fast) =>
    let packed := construct fields
    decide (packed = key) && decide (packed = fast)) = true := by decide +kernel

#print axioms bitFix_equation
#print axioms twoBitFix_equation
#print axioms vpnFix_equation
#print axioms key_equation
#print axioms fast_equation
#print axioms Rip.logapp_equation
#print axioms Standard.Object.loghead_source
#print axioms Standard.Pure.eql_native

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey
