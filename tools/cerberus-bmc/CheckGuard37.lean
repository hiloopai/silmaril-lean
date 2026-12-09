import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table] := args | IO.eprintln "usage: CheckGuard37 DAG ASSERTED TABLE"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Guard37.link r wire | IO.eprintln "rejected guard-37 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed 13/ref 7590 support [slot 130]"
  IO.println "checked scoped 37/ref 7592 parents [38,41], context [(41,359)], support [slot 397]"
  return 0
