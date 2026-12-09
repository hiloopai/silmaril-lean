module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions

private def fixture := include_str "fixtures/lifetime-load-kill-spine-assertions-v1.sexp"

-- Point the return ordinal at the equally true, structurally different
-- BindLet. Leave all term references, the projection, and the other slots fixed.
#guard (do
  let c ← decode fixture
  let rval := "rval!110"
  let good ← check c rval
  let wrong := { c with returnSlot := c.bindSlot }
  return atSlot c wrong.returnSlot == some good.bind && good.bind != good.ret &&
    (check wrong rval).isNone) == some true
