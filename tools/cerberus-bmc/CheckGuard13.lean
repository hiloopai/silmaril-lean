import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckGuard13 DAG ASSERTED TABLE"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Guard13.link r wire | IO.eprintln "rejected guard-13 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed node 13/ref 7590, ordered parents [14,15], support [slot 130]"
  IO.println "slot 130/ref 411: negated guard ref 298, pointer refs 406/294, loaded ref 364 and specified(23) ref 408"
  return 0
