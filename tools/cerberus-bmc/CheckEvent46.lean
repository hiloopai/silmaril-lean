import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event46.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table] := args | IO.eprintln "usage: CheckEvent46 DAG ASSERTED TABLE"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event46.link r wire | IO.eprintln "rejected Event-46 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; closed 46/ref 7600 support []; 47 inherited [(49,7599),(50,7596)]"
  IO.println "Event test [3,1022] and equality [1022,661] share one Event interpretation; 13/37 on the same wire"
  return 0
