import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckCoClock132 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := CoClock132.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected co-clock 132 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; 132/ref 8043 closed, support []"
  IO.println "134 retains slot 377; 138/139 retain slot 376; 137 and 131 are not checked"
  return 0
