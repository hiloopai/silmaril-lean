module

import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Thms

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder

example : Source.observations.all (fun (linear, args, state, miss, code, packed, result) =>
    decide (accessCode (args 6) = code ∧ key args = packed ∧ selectResult linear args state miss = result)) = true := by
  decide +kernel

#print axioms accessCode_equation
#print axioms key_equation
#print axioms select_equation
#print axioms Status.TlbKey.key_equation
#print axioms Status.TlbKey.fast_equation
#print axioms CacheLookup.select_equation

end Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder
