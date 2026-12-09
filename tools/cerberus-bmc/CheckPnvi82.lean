import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table,side] := args
    | IO.eprintln "usage: CheckPnvi82 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let w ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) w
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Pnvi82.link r w (← IO.FS.readBinFile side)
    | IO.eprintln "rejected exact PNVI endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; rewrite 87/ref 8078 closed, support []"
  IO.println "82/ref 8079 from [83,84] closed, support [slot 448]; 89 and 81 remain open"
  return 0
