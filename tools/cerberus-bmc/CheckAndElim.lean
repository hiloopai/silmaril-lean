module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim

public def main (args : List String) : IO UInt32 := do
  let [dag, asserted, edge] := args | do
    IO.eprintln "usage: CheckAndElim DAG ASSERTED EDGE"
    return 2
  let p ← IO.FS.readBinFile dag
  let a ← IO.FS.readBinFile asserted
  let e ← IO.FS.readBinFile edge
  if validate p a e then
    IO.println "accepted one asserted-parent and-elim (not a refutation)"
    return 0
  IO.eprintln "rejected and-elim edge"
  return 1
