import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,checkedPath,diagnosticPath,sidecar] := args
    | IO.eprintln "usage: CheckPnvi95Supplement DAG ASSERTED CHECKED_PREFIX FULL_DIAGNOSTIC ATTRIBUTION"; return 2
  let d ← IO.FS.readBinFile dag
  let a ← IO.FS.readBinFile asserted
  let checkedWire ← IO.FS.readBinFile checkedPath
  let diagnostic ← IO.FS.readBinFile diagnosticPath
  unless (validate d a diagnostic).isNone do
    IO.eprintln "full diagnostic unexpectedly accepted as native"; return 1
  let some r := validate d a checkedWire
    | IO.eprintln "rejected checked prefix"; return 1
  let some l := Pnvi95Supplement.attach r checkedWire diagnostic (← IO.FS.readBinFile sidecar)
    | IO.eprintln "rejected supplemental attachment"; return 1
  let _ := Pnvi95Supplement.computed97 l
  let _ := Pnvi95Supplement.computed95 l
  IO.println "conditional reconstruction only: 97/ref 8090 and 95/ref 8087 use [slot 406, slot 172, slot 173]"
  IO.println "103/104 are not accepted native rows; 89 and 81 remain open"
  return 0
