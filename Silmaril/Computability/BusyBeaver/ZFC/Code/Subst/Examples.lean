module

import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Thms
meta import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Thms

namespace Silmaril.Computability.BusyBeaver.ZFC.SubstCode

-- Bottom has code one and substitutes to itself, encoded as `some 1`.
#guard Nat.Partrec.Code.evaln (10 ^ 80) subst (Nat.pair 1 (PartrecCode.encList [])) = some 2

end Silmaril.Computability.BusyBeaver.ZFC.SubstCode
