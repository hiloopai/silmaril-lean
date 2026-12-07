module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay

public def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table] := args | do
    IO.eprintln "usage: CheckReplayTable DAG ASSERTED TABLE"
    return 2
  let p ← IO.FS.readBinFile dag
  let a ← IO.FS.readBinFile asserted
  let t ← IO.FS.readBinFile table
  if let some r := validate p a t then
    IO.println s!"accepted {r.entries.length} dependency-closed rows (not a refutation)"
    return 0
  IO.eprintln "rejected replay table"
  return 1
