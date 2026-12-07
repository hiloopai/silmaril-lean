import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Concrete.Parent2.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckConcreteTracker1280 DAG ASSERTED TABLE"; return 2
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  let some q := Parent1281.link r | IO.eprintln "rejected 1281 endpoint"; return 1
  let some a := Parent1281.Native.Tracked.attach q | IO.eprintln "rejected tracked attachment"; return 1
  let some _ := Parent1281.Native.Concrete.Parent2.check a | IO.eprintln "rejected 1280 dependency"; return 1
  IO.println "checked closed tracker leaf 1280/ref 7506; support [tracker], distinct from parent 1281's slots 172/173"
  return 0
