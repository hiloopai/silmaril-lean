import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckNativeSlots172173 DAG ASSERTED TABLE"; return 2
  let some result := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  let some q := Parent1281.link result | IO.eprintln "rejected 1281 endpoint"; return 1
  let some _ := Parent1281.Native.check q | IO.eprintln "rejected native slot elaboration"; return 1
  IO.println "172/ref 633: pointer 631 = allocated 632 (literal 1/ref 78, address 625)"
  IO.println "173/ref 634: alias 294 = same pointer 631"
  return 0
