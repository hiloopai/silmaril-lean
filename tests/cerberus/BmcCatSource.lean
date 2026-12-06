module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton

private def captured := CatSource.decode (include_str "fixtures/global-reader-branch-cat-source-v1.sexp")

private def linked : Option Bool := do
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
  return (CatSource.link lr (← captured)).isSome

#guard linked == some true

private def altered (f : CatSource.Capture → CatSource.Capture) : Option Bool :=
  captured.map (CatSource.checkTrees ∘ f)

private def delete (key : String) (a b : Nat) (c : CatSource.Capture) : CatSource.Capture :=
  {c with entries := c.entries.filter (fun e => e.ends != (key,a,b))}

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
#guard altered (fun c => {c with entries := c.entries.map fun e =>
  if e.ends == ("co-map",1,3) then {e with slots := some (2,4)} else e}) == some false
