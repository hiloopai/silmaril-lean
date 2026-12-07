import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckEvent346 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event346.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected Event-346 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed 346/ref 7608; support [919,588,396,1042,1258,292,399,402]"
  IO.println "347/ref 114 from [348,349,479] retains local (479,7607); 346 discharges it"
  return 0
