import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckEvent311 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event311.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected Event-311 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed 311/ref 7605 support [slot 396, slot 523, slot 402]"
  IO.println "312/ref 114 from [313,314,343] retains local (343,7604) and the same support; 311 discharges that local"
  IO.println "clock rewrites 327/330 use clock ref 1720, on Event #E_2/ref 664"
  return 0
