module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton
open TypedBranch.GuardBinding.Semantics.Decision (wireName)

private def wire := include_str "fixtures/global-reader-branch-pointer-v1.sexp"

private def checked (f : PointerSupport.Capture → PointerSupport.Capture := id) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let loc ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  let x ← PointerSupport.decode wire
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link joint m b
  let linked ← SameLocation.link target loc
  return (PointerSupport.link joint.link linked (f x)).isSome

#guard checked id == some true
#guard checked (fun c => {c with producers := c.producers.drop 1}) == some false
#guard checked (fun c => {c with producers := c.producers.map fun p =>
  if p.slot == 79 then {p with slot := 78} else p}) == some false
#guard checked (fun c => {c with producers := c.producers.map fun p =>
  if p.slot == 37 then {p with queued := p.constructed} else p}) == some false

private def replaceTerm (c : PointerSupport.Capture) (i : Nat) (t : MemoryAssertions.Node) :
    PointerSupport.Capture := {c with ast := {c.ast with terms := c.ast.terms.set! i t}}

private def dropScope (c : PointerSupport.Capture) : PointerSupport.Capture :=
  (do
    let p ← c.producers.find? (fun (p : PointerSupport.Producer) => p.role == "4")
    let .app _ [_,body] ← c.ast.terms[p.queued]? | none
    let n ← c.ast.terms[body]?
    return replaceTerm c p.queued n).getD c

private def flipScope (c : PointerSupport.Capture) : PointerSupport.Capture :=
  (do
    let yes ← c.producers.find? (fun (p : PointerSupport.Producer) => p.role == "3")
    let no ← c.producers.find? (fun (p : PointerSupport.Producer) => p.role == "4")
    let .app d [_,body] ← c.ast.terms[yes.queued]? | none
    let .app _ [neg,_] ← c.ast.terms[no.queued]? | none
    return replaceTerm c yes.queued (.app d [neg,body])).getD c

private def switchInitialPointer (c : PointerSupport.Capture) : PointerSupport.Capture :=
  (do
    let initial ← c.ast.rows.find? (fun (r : MemoryAssertions.Row) => r.aid == 0)
    let other ← c.ast.rows.find? (fun (r : MemoryAssertions.Row) => r.aid == 5)
    return {c with ast := {c.ast with rows := c.ast.rows.map fun (r : MemoryAssertions.Row) =>
      if r.aid == initial.aid then {r with pointer := other.pointer} else r}}).getD c

-- The allocation's exclusive upper bound is not the event's inclusive max.
private def exclusiveMax (c : PointerSupport.Capture) : PointerSupport.Capture :=
  {c with ast := {c.ast with terms := c.ast.terms.map fun
    | .int 3 => .int 4
    | x => x}}

#guard checked dropScope == some false
#guard checked flipScope == some false
#guard checked switchInitialPointer == some false
#guard checked exclusiveMax == some false

#guard checked (fun c => {c with ast := {c.ast with decls := c.ast.decls.map fun d =>
  if d.name == (wireName "base_addr_1!138") then {d with name := wireName "base_addr_2!138"} else d}}) == some false
