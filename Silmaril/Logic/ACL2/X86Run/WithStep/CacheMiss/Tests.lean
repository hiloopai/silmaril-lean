module

import Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.Pure.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss

open Standard Object

example : Source.observations.all (fun (linear, access, state, key, cache, entry, walked, result) =>
    decide (withEntry (fun _ _ _ => walked) cons linear access state key cache entry = result))
    = true := by decide +kernel

#print axioms honsAcons_equation
#print axioms miss_equation
#print axioms entry_equation
#print axioms select_equation
#print axioms select_compose
#print axioms Standard.Pure.mvNth_native
#print axioms Standard.Object.logtail_source
#print axioms CacheLookup.select_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheMiss
