import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table,sidecar] := args
    | IO.eprintln "usage: CheckPnvi121 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Pnvi121.link r wire (← IO.FS.readBinFile sidecar)
    | IO.eprintln "rejected exact PNVI endpoint"; return 1
  unless [115,116,118,120,122,127,128].all (fun n => (r.table.lookup n).isNone) do
    IO.eprintln "unexpected row beyond the checked cut"; return 1
  IO.println s!"accepted {r.table.length} rows; 119/ref 8109 and 121/ref 8112 have empty contexts and support"
  return 0
