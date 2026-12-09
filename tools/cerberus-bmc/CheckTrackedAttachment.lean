import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckTrackedAttachment DAG ASSERTED TABLE"; return 2
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  let some q := Parent1281.link r | IO.eprintln "rejected 1281 endpoint"; return 1
  let some a := Parent1281.Native.Tracked.attach q | IO.eprintln "rejected tracked attachment"; return 1
  IO.println s!"attached {a.slot.priorRows.length} prior rows (172/ref 633, 173/ref 634), slot 1315/ref {a.slot.root} with {a.slot.items.length} ordered payload items, effective tracker ref {r.packet.tracker}"
  return 0
