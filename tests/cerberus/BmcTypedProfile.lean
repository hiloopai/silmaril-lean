module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs

open Silmaril.Cerberus Bmc.GlobalScalarInit TypedProfile

private def capture : String := include_str "fixtures/global-reader-typed-v1.sexp"

#guard match decode capture with
  | none => false
  | some c => c.global.name.number == 483 && c.global.name.description == .objectAddress "g" &&
    c.reader.number == 484 && c.global.shape.literal == 17 && c.converter.number == 6 &&
    c.wrapper.load.globalRef.key == c.global.name.key && c.global.shape.ann.pureValue.length == 3 &&
    c.wrapper.load.pureAnn.length == 2

private def rejects (before after : String) : Bool :=
  let changed := capture.replace before after
  changed != capture && (decode changed).isNone

-- No inferred types, legacy location nodes, version fallbacks, or unrecognized
-- annotations. Changing just the procedure map key breaks the metadata join.
#guard rejects "($bmc_typed_profile 1" "($bmc_typed_profile 2"
#guard rejects "(BTy_ctype) (PEval (Vctype (Ctype" "($unit) (PEval (Vctype (Ctype"
#guard rejects "(BTy_ctype) (PEval (Vctype (Ctype" "(BTy_unit) (PEval (Vctype (Ctype"
#guard rejects "($typed_loc_unknown)" "($loc_unknown)"
#guard rejects "(Aexpr)" "(Acerb ($unit))"
#guard rejects "484 (SD_Id ($str \"read_g\"))) (Proc" "485 (SD_Id ($str \"read_g\"))) (Proc"
#guard rejects "($str \"read_g\")) ($tuple ($list" "($str \"g\")) ($tuple ($list"
