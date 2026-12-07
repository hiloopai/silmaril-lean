import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock70.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckCoClock70 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := CoClock70.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected co-clock 70 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed 70/ref 8014; support [400,401,395,394]"
  IO.println "70 from [71,72,61,75,78] retains the exact 8001 comparison as a disjunct; 69 and 67 remain open"
  return 0
