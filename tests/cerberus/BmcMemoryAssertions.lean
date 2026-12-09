module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.MemoryAssertions.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.MemoryAssertions.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private def wire := include_str "fixtures/global-reader-branch-memory-v1.sexp"

private def checked (f : MemoryAssertions.Capture → MemoryAssertions.Capture := id) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode wire
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  return MemoryAssertions.check joint (f m)

#guard checked id == some true

#guard (do
  let m ← MemoryAssertions.decode wire
  let rs ← m.groups.lookup "rf"
  return (m.queuePrefix, m.commonCount, m.genericCount, m.queueCount,
    rs.map (fun a => (a.aid,a.genericSlot,a.queueSlot)))) ==
  some (2,324,1134,1139,[(2,180,182),(5,181,183)])

#guard checked (fun m => {m with queuePrefix := m.queuePrefix + 1}) == some false
#guard checked (fun m => match m.rows with
  | a :: b :: tail => {m with rows := a :: {b with event := a.event} :: tail}
  | _ => m) == some false
#guard checked (fun m => match m.rows with
  | a :: b :: tail => {m with rows := {a with pointer := b.pointer} :: b :: tail}
  | _ => m) == some false
#guard checked (fun m => {m with groups := m.groups.map fun (label,xs) =>
  (label, if label == "rf" then xs.dropLast else xs)}) == some false
#guard checked (fun m => {m with groups := m.groups.map fun (label,xs) =>
  (label, match label,xs with
    | "rf", [a,b] => [{a with term := b.term}, {b with term := a.term}]
    | _,_ => xs)}) == some false
private def withoutSourceActivation (m : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let a ← (← m.groups.lookup "rf").head?
    let .app _ [_,b] ← m.terms[a.term]? | none
    let .app op [domain,loc,value,_] ← m.terms[b]? | none
    return {m with terms := m.terms.set! b (.app op [domain,loc,value])}).getD m

#guard checked withoutSourceActivation == some false

private def eraseYesDecision (m : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let gs ← m.groups.lookup "guard"
    let init ← gs[0]?
    let yes ← gs[3]?
    let .app _ [_,tt] ← m.terms[init.term]? | none
    let .app eq [lhs,_] ← m.terms[yes.term]? | none
    return {m with terms := m.terms.set! yes.term (.app eq [lhs,tt])}).getD m

#guard checked eraseYesDecision == some false
#guard checked (fun m => {m with terms := m.terms.push (.app 0 [m.terms.size])}) == some false
#guard (MemoryAssertions.decode (wire.replace "(select " "(unsupported ")).isNone
#guard (MemoryAssertions.decode (wire.replace "before-solver-add" "after-get-model")).isNone
