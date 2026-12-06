module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch.Skeleton
open TypedBranch.GuardBinding.Semantics.Decision (wireName)
open MemoryAssertions (Assertion Row)
open Silmaril.Logic.Smt

private def rf := ExactRf.decode (include_str "fixtures/global-reader-branch-exact-rf-v1.sexp")
private def mem := MemoryAssertions.decode (include_str "fixtures/global-reader-branch-memory-v1.sexp")

private def linked : Option Bool := do
  let c ← TypedBranch.decode (include_str "fixtures/global-reader-branch-typed-v1.sexp")
  let u ← (Branch.SkeletonV1.decode (include_str "fixtures/global-reader-branch-skeleton-v1.sexp")).toOption
  let p ← TypedBranch.Skeleton.decode (include_str "fixtures/global-reader-branch-provenance-v1.sexp")
  let g ← TypedBranch.GuardBinding.decode (include_str "fixtures/global-reader-branch-guard-v1.sexp")
  let d ← Dependencies.decode (include_str "fixtures/global-reader-branch-dependencies-v1.sexp")
  let k ← check c ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩ 22 u p
  let joint ← Dependencies.checkStaticActivity k d g
  return ExactRf.check joint (← mem) (← rf)

#guard linked == some true

private def altered (f : ExactRf.Capture → ExactRf.Capture) : Option Bool :=
  rf.map (ExactRf.checkTrees ∘ f)

private def changed (f : MemoryAssertions.Capture → MemoryAssertions.Capture)
    (c : ExactRf.Capture) : ExactRf.Capture := {c with ast := f c.ast}

-- Exact trees alone (without byte equality with the legacy memory sidecar)
-- reject these controls. Every branch is checked before any model is chosen.
#guard altered (fun c => {c with constructors := c.constructors.reverse}) == some true
#guard altered (fun c => {c with constructors := c.inverse :: c.constructors.drop 1}) == some false
#guard altered (fun c => {c with constructors := c.constructors.drop 1}) == some false
#guard altered (fun c => {c with constructors := c.constructors ++ [c.inverse]}) == some false
#guard altered (fun c => {c with eventSort := c.eventSort + 1}) == some false
#guard altered (fun c => {c with inverse := c.constructors.head!}) == some false

private def declaration (a : MemoryAssertions.Capture) (name : String) : Option Nat :=
  (List.range a.decls.size).find? fun i => (a.decls[i]?).any (·.name == wireName name)

private def retest (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let spec ← declaration a "specified_Int"
    let unspec ← declaration a "unspecified_Int"
    let par i := [SE.list [.atom "decl", .atom (toString i)]]
    return {a with decls := a.decls.map fun (d : MemoryAssertions.Declaration) =>
      if d.op == "is" && d.parameters == par spec then {d with parameters := par unspec} else d}).getD a

#guard altered (changed retest) == some false
#guard altered (changed fun a => {a with decls := a.decls.map fun d =>
  let params := [SE.list [.atom "symbol", .atom (wireName "get_Int")],
    .list [.atom "symbol", .atom (wireName "unspecified_Int")]]
  if d.name == (wireName "get_Int") then {d with parameters := params} else d}) == some false

private def rewriteApp (a : MemoryAssertions.Capture) (i : Nat) (f : List Nat → List Nat) :
    MemoryAssertions.Capture :=
  match a.terms[i]? with
  | some (.app d args) => {a with terms := a.terms.set! i (.app d (f args))}
  | _ => a

private def rfRoot (a : MemoryAssertions.Capture) (aid : Nat) : Option Nat := do
  let x ← (← a.groups.lookup "rf").find? (·.aid == aid)
  return x.term

private def reverseOffset (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  let ys := a.terms.map fun n => match n with
    | .app d [lhs,rhs] =>
      if (a.decls[d]?).any (·.op == "sub") &&
          (a.app lhs).any (fun (op,_) => op.name == wireName "get_index_pnvi")
      then .app d [rhs,lhs] else n
    | _ => n
  {a with terms := ys}

#guard altered (changed reverseOffset) == some false

private def rfBody (a : MemoryAssertions.Capture) (read : Nat) : Option (Nat × List Nat) := do
  let (_, [_,body]) ← a.app (← rfRoot a read) | none
  let (_,args) ← a.app body
  return (body,args)

private def swapSides (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let (_, [_,loc,_,_]) ← rfBody a 5 | none
    return rewriteApp a loc List.reverse).getD a

private def substituteActivation (source : Bool) (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let root ← rfRoot a 2
    let (_, [readAct,_]) ← a.app root | none
    let (body, [dom,loc,val,_]) ← rfBody a 2 | none
    if source then return rewriteApp a body (fun _ => [dom,loc,val,readAct])
    let zero ← (← a.groups.lookup "guard").find? (fun (e : Assertion) => e.aid == 0)
    let (_, [initialAct,_]) ← a.app zero.term | none
    return rewriteApp a root (fun xs => initialAct :: xs.drop 1)).getD a

#guard altered (changed swapSides) == some false
#guard altered (changed (substituteActivation true)) == some false
#guard altered (changed (substituteActivation false)) == some false

-- The implication must refer to rf_inv(read), not to a pre-chosen source
-- (even the initial Store, which is not excluded by this pass).
private def fixedInitial (a : MemoryAssertions.Capture) : MemoryAssertions.Capture :=
  (do
    let (_, [_,loc,_,_]) ← rfBody a 2 | none
    let (_, [_,src]) ← a.app loc | none
    let r ← a.rows.find? (fun (r : Row) => r.aid == 0)
    let initial ← a.terms[r.event]?
    return {a with terms := a.terms.set! src initial}).getD a

#guard altered (changed fixedInitial) == some false

private def substituteRhs (key : String) (dst src : Nat) (a : MemoryAssertions.Capture) :
    MemoryAssertions.Capture :=
  (do
    let xs ← a.groups.lookup key
    let d ← xs.find? (fun (e : Assertion) => e.aid == dst)
    let s ← xs.find? (fun (e : Assertion) => e.aid == src)
    let (_, [lhs,_]) ← a.app d.term | none
    let (_, [_,rhs]) ← a.app s.term | none
    return rewriteApp a d.term (fun _ => [lhs,rhs])).getD a

#guard altered (changed (substituteRhs "rval" 5 2)) == some false
#guard altered (changed (substituteRhs "guard" 4 3)) == some false
#guard altered (changed (substituteRhs "type" 0 2)) == some false
