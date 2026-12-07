module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted

public def main (args : List String) : IO UInt32 := do
  let [dag, projection] := args | do
    IO.eprintln "usage: CheckAsserted DAG ASSERTED"
    return 2
  let p ← IO.FS.readBinFile dag
  let a ← IO.FS.readBinFile projection
  if validate p a then
    IO.println "accepted asserted leaves only (not a refutation)"
    return 0
  IO.eprintln "rejected asserted projection"
  return 1
