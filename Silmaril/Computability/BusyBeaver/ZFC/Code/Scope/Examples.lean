module

import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Thms
meta import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Thms

namespace Silmaril.Computability.BusyBeaver.ZFC.ScopeCode

-- Mathlib's fuelled evaluator runs the explicit codes on small inputs. Pairing makes the
-- course-of-values stacks grow doubly exponentially, so only tiny codes stay feasible.
#guard Nat.Partrec.Code.evaln (10 ^ 60) PartrecCode.divMod32 70 = some (Nat.pair 6 2)
#guard Nat.Partrec.Code.evaln (10 ^ 60) requiredScope 1 = some 1
#guard Nat.Partrec.Code.evaln (10 ^ 60) requiredScope 0 = some 0

end Silmaril.Computability.BusyBeaver.ZFC.ScopeCode
