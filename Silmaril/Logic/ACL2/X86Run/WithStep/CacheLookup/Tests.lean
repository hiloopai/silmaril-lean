module

import Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup

open Standard Object

example : Source.lookupObservations.all (fun (key, cache, entry) =>
    decide (honsAssocEqual key cache = entry)) = true := by decide +kernel

example : Source.stateObservations.all (fun (linear, key, state, miss, cache, entry, result) =>
    decide (readCache state = cache ∧ lookup key cache = entry ∧
      selectResult linear key state miss = result)) = true := by decide +kernel

#print axioms honsEqual_equation
#print axioms honsAssocEqual_equation
#print axioms honsGet_equation
#print axioms readCache_equation
#print axioms readCacheA_equation
#print axioms readCache_of_rejected
#print axioms lookup_equation
#print axioms select_equation
#print axioms select_present
#print axioms Status.AppView.xr_equation
#print axioms CachedAddressResult.select_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup
