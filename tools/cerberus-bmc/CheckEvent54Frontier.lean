import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event54Frontier.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckEvent54Frontier DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event54Frontier.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected Event-54 frontier"; return 1
  IO.println s!"accepted {r.table.length} rows; 59/ref 7998 closed with support [394,402]"
  IO.println "57/ref 7601 has only local (57,7601) and no asserted support; 54/55/58 remain open"
  return 0
