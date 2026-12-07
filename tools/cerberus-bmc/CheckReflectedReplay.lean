import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Reflected

def readSource (s : String) : Option Asserted.Source :=
  if s == "tracker" then some .tracker else .slot <$> s.toNat?

def sourceName : Asserted.Source → String
  | .slot i => toString i
  | .tracker => "tracker"

def main (args : List String) : IO UInt32 := do
  let dag :: asserted :: table :: goal :: offered := args
    | IO.eprintln "usage: CheckReflectedReplay DAG ASSERTED TABLE ORDINAL [SLOT|tracker ...]"; return 2
  let dagBytes ← IO.FS.readBinFile dag
  let assertedBytes ← IO.FS.readBinFile asserted
  let some r := Replay.Scoped.validate dagBytes assertedBytes (← IO.FS.readBinFile table)
    | IO.eprintln "rejected linked replay"; return 1
  if some r.goal != goal.toNat? then
    IO.eprintln "wrong closed goal"; return 1
  let some tracker := namedTracker r.packet | IO.eprintln "rejected effective tracker"; return 1
  let some offered := offered.mapM readSource | IO.eprintln "invalid offered source"; return 2
  if !offered.isEmpty && !covers r offered then
    IO.eprintln "missing computed asserted dependency"; return 1
  if !coverage r then
    IO.eprintln "unsupported asserted dependency"; return 1
  let some a := Asserted.decode assertedBytes | return 1
  let covered := a.leaves.countP (fun leaf => (sourceQuote r.packet leaf.source).isSome)
  let support := String.intercalate "," (r.sources.map sourceName)
  IO.println s!"closed goal {r.goal}, ref {r.ref}; computed reflected sources [{support}]"
  IO.println s!"effective tracker ref {r.packet.tracker}: {Installed.smtName tracker.name}"
  IO.println s!"asserted reflection {covered}/{a.leaves.length}; tracking implication reflected: {(sourceQuote r.packet (.slot 1315)).isSome}"
  return 0
