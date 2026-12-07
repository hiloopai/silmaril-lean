import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed

def main (args : List String) : IO UInt32 := do
  let [dag, asserted] := args | IO.eprintln "usage: CheckInstalledAccessor DAG ASSERTED"; return 2
  let some result := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted)
    | IO.eprintln "rejected installed accessor slice"; return 1
  let b := result.binding
  IO.println s!"accepted installed slots 167/{b.readRef} and 169/{b.bindingRef}; loaded binding {b.slice.payload}"
  return 0
