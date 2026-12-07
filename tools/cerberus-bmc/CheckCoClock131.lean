import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckCoClock131 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := CoClock131.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected co-clock 131 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; 135/ref 8045 and 137/ref 8047 closed, support []"
  IO.println "131/ref 8015 from [132,133,136] closed, support [slot 376, slot 377]"
  return 0
