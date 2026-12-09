module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.HbRows.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private def captured := CatSource.decode (include_str "fixtures/global-reader-branch-cat-source-v1.sexp")
private def coverage := CatSource.decode (include_str "fixtures/global-reader-branch-coh-coverage-v1.sexp")

private inductive Coverage where | selected | coh | hb

private def hbRows := CatSource.decode (include_str "fixtures/global-reader-branch-hb-rows-v1.sexp")

private def linked (cap : Option CatSource.Capture) (mode : Coverage := .selected) : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  let m ← MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")
  let r ← ExactRf.decode (include_str "fixtures/global-reader-branch-exact-rf-v1.sexp")
  let lr ← ExactRf.link joint m r
  let c ← cap
  return match mode with
  | .selected => (CatSource.link lr c).isSome
  | .coh => CatSource.checkCohCoverage lr c
  | .hb => CatSource.HbRows.check lr c

#guard linked captured == some true
#guard linked captured .coh == some false
#guard linked hbRows .hb == some true
#guard linked coverage .hb == some false

private def altered (f : CatSource.Capture → CatSource.Capture) : Option Bool :=
  captured.map (CatSource.checkTrees ∘ f)

private def delete (key : String) (a b : Nat) (c : CatSource.Capture) : CatSource.Capture :=
  {c with entries := c.entries.filter (fun e => e.ends != (key,a,b))}

#guard linked coverage .coh == some true
#guard linked (coverage.map (delete "coh" 2 2)) .coh == some false
#guard linked (hbRows.map (delete "hb" 0 1)) .hb == some false

/-- Preserve the complete key and slot inventory, but supply the actual Event
5 root at the Event 2 slot. Typed diagonal checking must reject the swap. -/
private def wrongDiagonal (c : CatSource.Capture) : CatSource.Capture :=
  (do
    let other ← c.find "coh" 5 5
    return {c with entries := c.entries.map fun (e : CatSource.Entry) =>
      if e.ends == ("coh",2,2) then {e with term := other.term} else e}).getD c

#guard linked (coverage.map wrongDiagonal) .coh == some false
#guard altered (fun c => {c with entries := c.entries.reverse}) == some true
#guard altered (delete "coh" 1 1) == some false
#guard altered (delete "coh" 3 3) == some false
#guard altered (delete "po" 1 2) == some false
#guard altered (delete "sb_rf" 2 4) == some false
#guard altered (delete "co-map" 1 4) == some false
#guard altered (fun c => {c with entries := c.entries.map fun e =>
  if e.ends == ("coh",4,4) then {e with slots := e.slots.map fun (a,b) => (a,b+1)} else e}) == some false

private def mutateApp (c : CatSource.Capture) (i : Nat) (f : Nat → List Nat → Nat × List Nat) :
    CatSource.Capture :=
  match c.rf.ast.terms[i]? with
  | some (.app d args) =>
    let (d,as) := f d args
    {c with rf := {c.rf with ast := {c.rf.ast with terms := c.rf.ast.terms.set! i (.app d as)}}}
  | _ => c

private def reverseClock (c : CatSource.Capture) : CatSource.Capture :=
  (do
    let e ← c.find "sb_rf" 4 2
    let (_, [_,clock]) ← c.rf.ast.app e.term | none
    return mutateApp c clock (fun d as => (d,as.reverse))).getD c

private def dropInitialIntermediate (c : CatSource.Capture) : CatSource.Capture :=
  (do
    let e ← c.find "fr" 2 1
    let (_, [_,rhs]) ← c.rf.ast.app e.term | none
    let (_, [diff,_,_]) ← c.rf.ast.app rhs | none
    let (_, [composition,_]) ← c.rf.ast.app diff | none
    return mutateApp c composition (fun d as => (d,as.drop 1))).getD c

private def swapHb (c : CatSource.Capture) : CatSource.Capture :=
  (do
    let e ← c.find "hb" 1 2
    let x ← c.find "hb-export" 1 2
    let (_, [lhs,_]) ← c.rf.ast.app e.term | none
    let (_, [exported,_]) ← c.rf.ast.app x.term | none
    let .app exportId _ ← c.rf.ast.terms[exported]? | none
    return mutateApp c lhs (fun _ as => (exportId,as))).getD c

#guard altered reverseClock == some false
#guard altered dropInitialIntermediate == some false
#guard altered swapHb == some false
#guard linked (hbRows.map swapHb) .hb == some false

private def swapStepOperands (c : CatSource.Capture) : CatSource.Capture :=
  (do
    let e ← c.find "hb" 0 1
    let (_, [_,rhs]) ← c.rf.ast.app e.term | none
    let (_, [body,_,_]) ← c.rf.ast.app rhs | none
    let (_, [base,_]) ← c.rf.ast.app body | none
    return mutateApp c base (fun d as => (d,as.reverse))).getD c

#guard linked (hbRows.map swapStepOperands) .hb == some false
#guard altered (fun c => {c with entries := c.entries.map fun e =>
  if e.ends == ("co-map",1,3) then {e with slots := some (2,4)} else e}) == some false
