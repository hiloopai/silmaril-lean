module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

private def wire (mode disj : String) (tracker : String := "0") (move : Bool := false) : ByteArray :=
  let roots := (List.range 1316).map fun i =>
    if i == 1315 then "7" else if changed.contains i then "6"
    else if move && i == 0 then "2" else "5"
  s!"(typed-or-dag-v1 (pin b3e11ea334e95359907d4abf9194f0e7fedc6c6a) (proof-mode {mode})
    (datatypes) (nodes
      (0 bool (app (uf x74 () bool) ()))
      (1 bool (app (uf x61 () bool) ()))
      (2 bool (app (uf x62 () bool) ()))
      (3 bool (app (uf x63 () bool) ()))
      (4 bool (app (op not (bool) bool) (3)))
      (5 bool (app (op and (bool bool) bool) (0 1 2 3)))
      (6 bool (app (op or (bool bool) bool) ({disj})))
      (7 bool (app (op implies (bool bool) bool) ({tracker} 5))))
    (assertions {String.intercalate " " roots}) (tracker {tracker}))".toUTF8

private def disabled := wire "0" "1 2 4"
#guard validate disabled (wire "1" "4 2 1")
#guard !(validate disabled (wire "1" "4 2"))
#guard !(validate disabled (wire "1" "4 2 2"))
#guard !(validate disabled (wire "1" "4 2 1" "3"))
#guard !(validate disabled (wire "1" "4 2 1" "0" true))
#guard !(validate disabled (wire "0" "4 2 1"))