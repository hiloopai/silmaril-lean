module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton SameLocation
open TypedBranch.GuardBinding.Semantics.Decision (wireName)

private def wire := include_str "fixtures/global-reader-branch-same-loc-v1.sexp"

private def checked (f : SameLocation.Capture → SameLocation.Capture := id) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let b ← TargetBounds.decode (include_str "fixtures/global-reader-branch-bounds-v1.sexp")
  let loc ← SameLocation.decode wire
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,TargetBounds.low,TargetBounds.high,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let target ← TargetBounds.link joint m b
  return (SameLocation.link target (f loc)).isSome

#guard checked id == some true
#guard (do
  let c ← SameLocation.decode wire
  let first ← c.entries.head?
  let last ← c.entries.getLast?
  return (c.entries.length, (c.entries.filter (fun p => p.firstId == p.secondId)).length,
    first.genericSlot, last.genericSlot, first.queueSlot, last.queueSlot)) == some (36,6,252,287,254,289)

#guard checked (fun c => {c with entries := c.entries.filter (fun p => p.ends != (0,0))}) == some false
#guard checked (fun c => {c with entries := c.entries.filter (fun p => p.ends != (5,0))}) == some false
#guard checked (fun c => {c with entries := c.entries.map fun p =>
  if p.ends == (2,0) then {p with firstId := 99} else p}) == some false
#guard checked (fun c => {c with entries := c.entries.map fun p =>
  if p.ends == (2,0) then {p with firstId := 0, secondId := 2} else p}) == some false
#guard checked (fun c => {c with entries := c.entries.map fun p =>
  if p.ends == (2,0) then {p with queueSlot := p.queueSlot + 1} else p}) == some false

private def swapLhs (c : SameLocation.Capture) : SameLocation.Capture :=
  (do
    let p ← c.entries.find? (fun (p : Entry) => p.ends == (5,0))
    let .app _ [lhs,_] ← c.ast.terms[p.term]? | none
    let .app d [a,b] ← c.ast.terms[lhs]? | none
    return {c with ast.terms := c.ast.terms.set! lhs (.app d [b,a])}).getD c

private def swapUpperComparison (c : SameLocation.Capture) : SameLocation.Capture :=
  (do
    let p ← c.entries.find? (fun (p : Entry) => p.ends == (2,0))
    let .app _ [_,rhs] ← c.ast.terms[p.term]? | none
    let .app _ [_,upper] ← c.ast.terms[rhs]? | none
    let .app d [a,b] ← c.ast.terms[upper]? | none
    return {c with ast.terms := c.ast.terms.set! upper (.app d [b,a])}).getD c

private def strictSpan (c : SameLocation.Capture) : SameLocation.Capture :=
  {c with ast.decls := c.ast.decls.map fun d =>
    if d.op == "le" then {d with op := "lt", name := wireName "<"} else d}

private def foreignConstructor (c : SameLocation.Capture) : SameLocation.Capture :=
  let name := wireName "#Foreign"
  {c with ast.decls := c.ast.decls.map fun d =>
    if d.name == (wireName "#E_0") then {d with name, parameters := [.list [.atom "symbol", .atom name]]} else d}

#guard checked swapLhs == some false
#guard checked swapUpperComparison == some false
#guard checked strictSpan == some false
#guard checked foreignConstructor == some false

private def value (start : Nat → Int) (loc : Nat → Nat → Bool) : Valuation :=
  ⟨start, fun i => start i + 3, loc⟩

private def evaluate (c : SameLocation.Capture) (v : Valuation) (p : Entry) : Option Bool :=
  (formula c.ast 8 p.term).map (Formula.eval v)

#guard (do
  let c ← SameLocation.decode wire
  return c.entries.all (fun p => evaluate c (value (fun _ => 104) (fun _ _ => true)) p == some true)) == some true

private def pair (which : Nat × Nat) (start : Nat → Int) (relation : Bool) : Option Bool := do
  let c ← SameLocation.decode wire
  let p ← c.entries.find? (fun p => p.ends == which)
  evaluate c (value start (fun _ _ => relation)) p

private def mix (which : Nat × Nat) (idx : Int) (relation : Bool) : Option Bool :=
  pair which (fun i => if i == 0 then 17 else idx) relation

-- Initial write span [17,20]: the endpoint is included in both orientations.
-- The following index does not satisfy the captured equation with a true bit.
#guard mix (0,2) 20 true == some true
#guard mix (2,0) 20 true == some true
#guard mix (0,5) 21 true == some false
#guard mix (5,0) 21 false == some true

-- Read/read requires equality even when two four-byte spans overlap;
-- write/write uses either base in the other span.
#guard pair (2,5) (fun i => if i == 2 then 17 else 20) false == some true
#guard mix (1,0) 20 true == some true
#guard mix (0,1) 20 true == some true
