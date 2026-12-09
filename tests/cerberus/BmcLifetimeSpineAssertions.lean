module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Converter.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions

private def fixture := include_str "fixtures/lifetime-load-kill-spine-assertions-v2.sexp"

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics (eventId)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision (wireName)

private def names : Converter.Names :=
  ⟨"_491_510!87", "load__490_509!95", "ret_read_g_484{104}!97", "#E_5", "n_457_511!88", "r_396_513!90", "dlt_395_512!89", "r_396_515!92", "dlt_395_514!91"⟩

#guard (do
  let c ← decode fixture
  let _ ← Converter.check c names "rval!110" 27
  let wrong := { names with unsignedR := names.signedR }
  return eventId (wireName names.event) == some 5 &&
    (Converter.check c wrong "rval!110" 27).isNone) == some true

-- Point the return ordinal at the equally true, structurally different
-- BindLet. Leave all term references, the projection, and the other slots fixed.
#guard (do
  let c ← decode fixture
  let rval := "rval!110"
  let good ← check c rval
  let wrong := { c with returnSlot := c.bindSlot }
  return atSlot c wrong.returnSlot == some good.bind && good.bind != good.ret &&
    (check wrong rval).isNone) == some true
