module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.RestoredTyped

private def replay := decode (
  (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-body-vc3-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-body-vc1-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-restored-model-v1.sexp") ++
  (include_str "fixtures/global-reader-branch-restored-typed-v1.sexp"))

#guard (do
  let r ← replay
  let l ← link r
  pure (r.typed.pointer.leftProv, r.typed.loaded.left, l.table[r.body1.vcRoot]?,
    l.table[r.body3.vcRoot]?, l.table[r.capture.tracker]?)) ==
  some (1, 17, some (some true), some (some true), some none)

private def changePointer (f : PointerRead → PointerRead) : Option Bool :=
  replay.map fun r => (link {r with typed := {r.typed with pointer := f r.typed.pointer}}).isSome

-- Hold the constructor/field readouts fixed, but substitute the producer or slot.
#guard changePointer (fun p => {p with producer := {p.producer with binding := 76}}) == some false
#guard changePointer (fun p => {p with producer := {p.producer with slot := 173}}) == some false
#guard changePointer (fun p => {p with rightIndex := p.rightIndex + 1}) == some false
