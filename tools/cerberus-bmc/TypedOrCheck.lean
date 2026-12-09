module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

/-- Validate the original native wire files, without the Python comparator. -/
public def main (args : List String) : IO UInt32 := do
  let [disabled, enabled] := args | do
    IO.eprintln "usage: TypedOrCheck DISABLED_DAG ENABLED_DAG"
    return 2
  let d ← IO.FS.readBinFile disabled
  let e ← IO.FS.readBinFile enabled
  if validate d e then
    IO.println "accepted typed packet transport (not a proof check)"
    return 0
  IO.eprintln "rejected typed packet transport"
  return 1
