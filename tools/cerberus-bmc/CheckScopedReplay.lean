import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, ordinal] := args | IO.eprintln "usage: CheckScopedReplay DAG ASSERTED TABLE ORDINAL"; return 2
  let some result := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  if some result.goal != ordinal.toNat? then
    IO.eprintln "wrong closed goal ordinal"
    return 1
  IO.println s!"accepted {result.table.length} rows; closed goal {result.goal}, ref {result.ref} (not a refutation)"
  return 0
