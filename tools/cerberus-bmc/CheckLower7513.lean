import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Lower.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Bounds.Realization.Lower

def main (args : List String) : IO UInt32 := do
  let [dag,asserted] := args | IO.eprintln "usage: CheckLower7513 DAG ASSERTED"; return 2
  let some p := decodeLinked true (← IO.FS.readBinFile dag)
    | IO.eprintln "rejected DAG"; return 1
  let some a := Asserted.decode (← IO.FS.readBinFile asserted)
    | IO.eprintln "rejected asserted section"; return 1
  if !Asserted.check p a then IO.eprintln "rejected asserted link"; return 1
  let some c := check p | IO.eprintln "rejected exact lower elaboration"; return 1
  IO.println s!"slot 1315 ref {c.slot.root}, tracker {p.tracker}: {repr c.link.refs}"
  IO.println "ref 7513 elaborates to built-in le(min(prov(pointer)), index(address(pointer)))"
  return 0
