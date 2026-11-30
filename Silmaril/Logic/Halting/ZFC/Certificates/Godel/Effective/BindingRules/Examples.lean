module

import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms
meta import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

-- Under a binder, index zero stays bound and the free index moves from one to two.
#guard weakenCode 1 1097 == some 4169
#guard instantiateCode 2 1 1097 == some 4169
#guard formulaWellScoped 2 4169

-- Noninjective substitution, a missing image, and a malformed bottom code.
#guard substCode [0, 0] 98 == some 2
#guard (substCode [] 2).isNone
#guard (substCode [0] 33).isNone
#guard (instantiateCode 0 0 2).isNone

#guard allIntroPremise 1 [2] 1097 == some ([98], 34)
#guard allElimPremise 1 34 0 2 == some 1097
#guard (allElimPremise 1 34 0 1).isNone
#guard exIntroPremise 1 0 1098 == some 2
#guard exElimPremises 1 [2] 34 2 == some (1098, [34, 98], 98)
#guard eqSubPremises 2 34 0 1 66 == some (34, 2)
#guard (eqSubPremises 2 34 0 1 2).isNone

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
