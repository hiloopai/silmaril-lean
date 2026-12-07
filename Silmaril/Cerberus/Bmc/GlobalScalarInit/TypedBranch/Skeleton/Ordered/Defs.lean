module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.Defs

/-! Raw action and relation order observed at the enumerator's extraction call. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered

open Enumerator
open Silmaril.Logic.Smt
open _root_.Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
open GuardBinding.Semantics.Decision (wireName)

def natural : SE → Option Nat
  | .atom s => s.toNat?
  | _ => none

structure Event where
  aid : Nat
  term : Nat
  deriving BEq

structure Relation where
  name : String
  edges : List (Nat × Nat)
  deriving BEq

structure Execution where
  iteration : Nat
  functionKey : Nat
  initialTid : Int
  events : List Event
  projectedEvents : List Event
  relations : List Relation
  raceFree : Bool
  deriving BEq

structure Capture where
  functionKey : Nat
  executions : List Execution
  deriving BEq

def eventOf : SE → Option Event
  | .list [a,t] => do return ⟨← natural a,← natural t⟩
  | _ => none

def edgeOf : SE → Option (Nat × Nat)
  | .list [a,b] => do return (← natural a,← natural b)
  | _ => none

def relationOf : SE → Option Relation
  | .list [.atom name,.list edges] => do return ⟨name,← edges.mapM edgeOf⟩
  | _ => none

def executionOf : SE → Option Execution
  | .list [.atom "execution",it,fn,tid,
      .list [.atom "events",.list es],
      .list [.atom "projected-events",.list ps],
      .list [.atom "relations",.list rs],
      .list [.atom "race-free",.atom race]] => do
    return ⟨← natural it,← natural fn,← (match tid with | .atom s => s.toInt? | _ => none),← es.mapM eventOf,← ps.mapM eventOf,
      ← rs.mapM relationOf,← if race == "true" then some true else if race == "false" then some false else none⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 64*1024 then none else
    let some [.list (.atom "ordered-v1" :: .list [.atom "stage",.atom "generic-model-before-block"] ::
      .list [.atom "pin",.atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"] ::
      .list [.atom "function-key",fn] :: xs)] := readForms input.toUTF8.data.toList | none
    let k ← natural fn
    if xs.isEmpty || xs.length > 32 then none else
      return ⟨k,← xs.mapM executionOf⟩

def relation (e : Execution) (name : String) : Option Relation := e.relations.find? (·.name == name)

def ids (xs : List Event) : List Nat := xs.map Event.aid

def relationNames (e : Execution) : List String := e.relations.map Relation.name

def relationFamiliesOk (e : Execution) : Bool :=
  relationNames e == ["po","asw","rf","co"] &&
    (relationNames e).eraseDups == relationNames e

def addressLeaf (e : Projected.Execution) (aid : Nat) (tag : String) (declName : String) :
    Option (Nat × Int) := do
  let field ← e.readout aid tag
  let (decl,_) ← e.ast.app field.term
  if decl.name != wireName declName then none else
    let (valueDecl,args) ← e.ast.app field.value
    if valueDecl.name != wireName "addr_pnvi" || args.length != 1 then none else
      let leaf := args.head!
      let .int z ← e.ast.terms[leaf]? | none
      some (leaf,z)

def addressShape (e : Projected.Execution) : Option (Nat × Nat × Int × Int) := do
  let aid ← e.active.head?.map Projected.Action.aid
  let (baseTerm,base) ← addressLeaf e aid "base" "addr!159"
  let (maxTerm,max) ← addressLeaf e aid "max" "addr_max!158"
  if baseTerm != 163 || maxTerm != 166 || max - base != 3 || base < 0 || base > max then none else
    if e.active.all fun a =>
        (addressLeaf e a.aid "base" "addr!159").any (fun (_,z) => z == base) &&
        (addressLeaf e a.aid "max" "addr_max!158").any (fun (_,z) => z == max) then
      some (baseTerm,maxTerm,base,max)
    else none

def astEqExceptAddress (a b : MemoryAssertions.Capture) : Bool :=
  a.functionKey == b.functionKey && a.queuePrefix == b.queuePrefix &&
    a.commonCount == b.commonCount && a.genericCount == b.genericCount &&
    a.queueCount == b.queueCount && a.rows == b.rows && a.groups == b.groups &&
    a.sorts == b.sorts && a.decls == b.decls && a.terms.size == b.terms.size &&
    (List.range a.terms.size).all fun i =>
      if i == 163 || i == 166 then
        match a.terms[i]?, b.terms[i]? with | some (.int _), some (.int _) => true | _,_ => false
      else a.terms[i]? == b.terms[i]?

def executionEqExceptAddress (a b : Projected.Execution) : Bool :=
  a.iteration == b.iteration && a.initialTid == b.initialTid && a.sources == b.sources &&
    a.reads == b.reads && a.active == b.active && a.projected == b.projected &&
    a.threads == b.threads && a.sc == b.sc && a.relations == b.relations && a.block == b.block &&
    a.literals == b.literals && a.retExpr == b.retExpr && a.retValue == b.retValue &&
    a.raceFree == b.raceFree && astEqExceptAddress a.ast b.ast

def projectedEqExceptObservedAddresses (actual expected : Projected.Capture) : Bool :=
  actual.functionKey == expected.functionKey && actual.executions.length == expected.executions.length &&
    (actual.executions.zip expected.executions).all fun (a,b) =>
      (addressShape a).isSome && (addressShape b).isSome &&
      (addressShape a).map (fun (bt,mt,_,_) => (bt,mt)) ==
        (addressShape b).map (fun (bt,mt,_,_) => (bt,mt)) &&
      executionEqExceptAddress a b

def coCapturedJoin (o : Capture) (p : Projected.Capture) : Bool :=
  o.functionKey == p.functionKey && o.executions.length == p.executions.length &&
    (o.executions.zip p.executions).all fun (oe,pe) =>
      oe.iteration == pe.iteration &&
      (oe.events.map Event.aid).isPerm (pe.active.map Projected.Action.aid) &&
      (oe.projectedEvents.map Event.aid).isPerm (pe.projected.map Projected.Action.aid) &&
      oe.events.all fun x => (pe.source x.aid).any (fun s => s.event == x.term) &&
      oe.projectedEvents.all fun x => (pe.source x.aid).any (fun s => s.event == x.term) &&
      relationNames oe == ["po","asw","rf","co"] &&
      ["po","asw","rf","co"].all fun name =>
        match Ordered.relation oe name, pe.relation "core" (wireName name) with
        | some or, some pr => pr.upstreamActive == some or.edges
        | _,_ => false

def agreesEnumerator (c : Capture) (r : Enumerator.Capture) : Bool :=
  c.functionKey == r.ast.functionKey && c.executions.length == r.iterations.length &&
    (c.executions.zip r.iterations).all fun (e,it) =>
      e.functionKey == c.functionKey && e.iteration == it.ordinal && relationFamiliesOk e

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered
