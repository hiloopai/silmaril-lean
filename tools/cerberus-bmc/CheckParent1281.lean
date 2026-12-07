import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | IO.eprintln "usage: CheckParent1281 DAG ASSERTED TABLE"; return 2
  let some result := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Parent1281.link result | IO.eprintln "rejected 1281 endpoint"; return 1
  let [some b, some a, some h, some conflict] := [1197,1199,1285,1282].map (fun n => result.table.lookup n)
    | IO.eprintln "missing checked rows"; return 1
  if b.ref != 633 || !(b.sources == [.slot 172]) || a.ref != 634 || !(a.sources == [.slot 173]) ||
      !(h.context == [(1285,h.ref)]) || !h.sources.isEmpty ||
      !(conflict.context == [(1285,h.ref)]) || !(conflict.sources == result.sources) then
    IO.eprintln "wrong source or local context inheritance"; return 1
  IO.println s!"accepted {result.table.length} rows; closed goal 1281/ref {result.ref}; only slots 172/ref 633 and 173/ref 634"
  IO.println s!"1282 conflict preserved the two asserted slots and local equality 1285/ref {h.ref}; 1281 discharged only the local equality"
  return 0
