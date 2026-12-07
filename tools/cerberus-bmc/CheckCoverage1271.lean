import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Coverage1271.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckCoverage1271 DAG ASSERTED TABLE"; return 2
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Coverage1271.link r | IO.eprintln "rejected coverage endpoint"; return 1
  let some conflict := r.table.lookup 1272 | IO.eprintln "missing coverage conflict"; return 1
  IO.println s!"accepted {r.table.length} rows; closed goal 1271/ref 7589; support []"
  IO.println s!"1272 uses tests 417/419 on operand 416; exact local context {repr conflict.context} discharged"
  return 0
