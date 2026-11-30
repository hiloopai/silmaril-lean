module

import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms
meta import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Thms

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

-- Equality of index zero requires a variable until a binder introduces it.
#guard requiredScope 2 == some 1
#guard requiredScope 73 == some 0
#guard !formulaWellScoped 0 2
#guard formulaWellScoped 0 73
#guard requiredScope (32 * Nat.pair 2 98 + 5) == some 2

-- A malformed body, a nonzero bottom payload, and an unknown tag fail at any scope.
#guard (requiredScope 9).isNone
#guard (requiredScope 33).isNone
#guard (requiredScope 11).isNone

#guard checkHypothesis 0 [73] 73
#guard !checkHypothesis 0 [1] 73
#guard !checkHypothesis 0 [2] 2
#guard checkReflexivity 1 0 2
#guard !checkReflexivity 0 0 2
#guard !checkReflexivity 1 0 1

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
