module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.WritePayload.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton
open TypedBranch.GuardBinding.Semantics.Decision (wireName)

private def wire := include_str "fixtures/global-reader-branch-write-payload-v1.sexp"

private def checked (f : WritePayload.Capture → WritePayload.Capture := id)
    (mem : MemoryAssertions.Capture → MemoryAssertions.Capture := id) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let base ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let m := mem base
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let l ← SameLocation.decode (include_str "fixtures/global-reader-branch-same-loc-v1.sexp")
  let ptr ← PointerSupport.decode (include_str "fixtures/global-reader-branch-pointer-v1.sexp")
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link joint m b
  let loc ← SameLocation.link target l
  let linked ← PointerSupport.Semantics.attach joint loc ptr
  let x ← WritePayload.decode wire
  return (WritePayload.link linked (f x)).isSome

#guard checked id == some true
#guard checked (fun c => {c with producers := c.producers.filter (·.slot != 76)}) == some false
#guard checked (fun c => {c with producers := c.producers.map fun p =>
  if p.slot == 74 then {p with slot := 75} else p}) == some false
#guard checked (fun c => {c with producers := c.producers.map fun p =>
  if p.slot == 35 then {p with queued := p.constructed} else p}) == some false

private def changeTerms (f : MemoryAssertions.Capture → MemoryAssertions.Capture)
    (c : WritePayload.Capture) : WritePayload.Capture := {c with ast := f c.ast}

private def spliceArmRhs (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let group ← a.groups.lookup "wval"
    let yes ← group.find? (fun (p : MemoryAssertions.Assertion) => p.aid == 3)
    let no ← group.find? (fun (p : MemoryAssertions.Assertion) => p.aid == 4)
    let .app d [lhs,_] ← a.terms[yes.term]? | none
    let .app _ [_,rhs] ← a.terms[no.term]? | none
    return {a with terms := a.terms.set! yes.term (.app d [lhs,rhs])}).getD a

#guard checked (changeTerms spliceArmRhs) == some false
-- The old memory attachment checks the wrapper but does not by itself check
-- the exact ordinary operand under the wrapper.
#guard checked id spliceArmRhs == some false

private def changeRawOperand (aid src : Nat) (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  match a.rows.find? (·.aid == src) with
  | none => a
  | some r => {a with rows := a.rows.map fun p => if p.aid == aid then {p with value := r.value} else p}

#guard checked (changeTerms (changeRawOperand 0 1)) == some false
#guard checked (changeTerms (changeRawOperand 1 3)) == some false

private def dropArmGate (c : WritePayload.Capture) : WritePayload.Capture :=
  (do
    let p ← c.producers.find? (fun (p : WritePayload.Producer) => p.slot == 20)
    let .app d (_ :: xs) ← c.ast.terms[p.queued]? | none
    return changeTerms (fun a => {a with terms := a.terms.set! p.queued (.app d xs)}) c).getD c

#guard checked dropArmGate == some false
#guard checked (changeTerms fun a => {a with terms := a.terms.map fun
  | .int (-1) => .int 1
  | x => x}) == some false

#guard checked (changeTerms fun a => {a with decls := a.decls.map fun d =>
  if d.name == (wireName "get_Int") then {d with name := wireName "foreign-field"} else d}) == some false
#guard checked (changeTerms fun a => {a with decls := a.decls.map fun d =>
  if d.op == "is" then {d with parameters := []} else d}) == some false
#guard checked (changeTerms fun a => {a with decls := a.decls.map fun d =>
  if d.name == (wireName "base_loaded_int") then {d with name := wireName "wrong-wrapper"} else d}) == some false
