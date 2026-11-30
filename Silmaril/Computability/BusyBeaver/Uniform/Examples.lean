module

import Silmaril.Computability.BusyBeaver.Uniform.Thms
meta import Silmaril.Computability.BusyBeaver.Uniform.Defs
meta import Silmaril.Computability.BusyBeaver.Uniform.Bootstrap.Defs
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.BusyBeaver

-- This code exceeds both legacy dimensions. Its one defined entry wraps the written
-- symbol and target, then executes the missing instruction on the next attempt.
private def sparse : TableCode := (30, 12, [[some (14, true, 32)]])

#guard (sparse.runFrom (TableCode.init 0 []) 1).map Prod.fst = some 1
#guard (sparse.runFrom (TableCode.init 0 []) 2).isNone
#guard sparse.decode.machine.haltWithin 2 = some 2
#guard sparse.normalize.entry 0 0 = some (1, true, 1)
#guard sparse.normalize.2.2.length = 31

-- The body moves left from a one to a blank, and then halts. The startup must
-- return to the loaded one before handing over to the body.
private def body : TableCode := (0, 1, [[none, some (1, false, 0)]])

#guard (body.load 0 [1]).decode.machine.haltWithin 3 = none
#guard (body.load 0 [1]).decode.machine.haltWithin 4 = some 4
#guard ((body.load 0 [1]).runFrom (TableCode.init 0 []) 4).isNone

end Silmaril.Computability.BusyBeaver
