module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37

open Silmaril.Logic.Smt (SE)

def eventSort : SE := .list [.atom "dt", .atom "x4576656e74"]
def event3 : SE := .list [eventSort, .list [.atom "ctor", .atom "x4576656e74", .atom "3"], .list []]
def eventGuard : SE :=
  .list [boolSort, .list [.atom "uf", .atom "x677561726421313632", .list [eventSort], boolSort], .list [event3]]
def installed : SE := eqTerm boolSort eventGuard Guard13.guardTerm

def clause : SE := Guard13.orTerm (notTerm eventGuard) Guard13.guardTerm

def axiomClause : SE :=
  .list [boolSort, .list [.atom "op", .atom "or", .list [boolSort,boolSort], boolSort],
    .list [notTerm eventGuard, Guard13.guardTerm, notTerm installed]]

def paths (r : Result) : Bool :=
  [(1318,[1172,298]),(1172,[661]),(661,[]),(359,[298])].all
    (fun (k, kids) => Guard13.childrenAt r.packet.nodes k kids) &&
  [(7592,[1172]),(7593,[1318]),(7594,[7592,298,7593]),(7595,[7592,298])].all
    (fun (k, kids) => Guard13.childrenAt r.terms k kids)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e] := rows.filter (fun r => [37,38,39,40,41].contains r.ordinal) | return false
  match a,b,c,d,e with
  | ⟨40,1318,.core .asserted⟩, ⟨39,7594,.propositional []⟩, ⟨38,7595,.propositional [39,40]⟩,
    ⟨41,359,.boolHypothesis⟩, ⟨37,7592,.propositional [38,41]⟩ => return true
  | _,_,_,_,_ => return false

structure Linked (r : Result) (wire : ByteArray) where
  guardedBinding : Guard13.Linked r wire
  sourceRef : Asserted.sourceRef r.packet (.slot 397) = some 1318
  sourceTerm : meaning r.packet.nodes 1318 = some installed
  hypothesisTerm : meaning r.terms 359 = some (notTerm Guard13.guardTerm)
  resultTerm : meaning r.terms 7592 = some (notTerm eventGuard)
  clauseTerm : meaning r.terms 7595 = some clause
  axiomTerm : meaning r.terms 7594 = some axiomClause
  assertedRow : r.table.lookup 40 = some ⟨1318,[],[.slot 397]⟩
  axiomRow : r.table.lookup 39 = some ⟨7594,[],[]⟩
  clauseRow : r.table.lookup 38 = some ⟨7595,[],[.slot 397]⟩
  localRow : r.table.lookup 41 = some ⟨359,[(41,359)],[]⟩
  resultRow : r.table.lookup 37 = some ⟨7592,[(41,359)],[.slot 397]⟩
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true

def link (r : Result) (wire : ByteArray) : Option (Linked r wire) := do
  let binding ← Guard13.link r wire
  if h : Asserted.sourceRef r.packet (.slot 397) = some 1318 ∧
      meaning r.packet.nodes 1318 = some installed ∧
      meaning r.terms 359 = some (notTerm Guard13.guardTerm) ∧
      meaning r.terms 7592 = some (notTerm eventGuard) ∧
      meaning r.terms 7595 = some clause ∧ meaning r.terms 7594 = some axiomClause ∧
      r.table.lookup 40 = some ⟨1318,[],[.slot 397]⟩ ∧ r.table.lookup 39 = some ⟨7594,[],[]⟩ ∧
      r.table.lookup 38 = some ⟨7595,[],[.slot 397]⟩ ∧ r.table.lookup 41 = some ⟨359,[(41,359)],[]⟩ ∧
      r.table.lookup 37 = some ⟨7592,[(41,359)],[.slot 397]⟩ ∧ paths r = true ∧ wiring r.packet wire = true then
    let ⟨s,t,g,y,cl,ax,a,b,c,d,e,p,w⟩ := h
    some ⟨binding,s,t,g,y,cl,ax,a,b,c,d,e,p,w⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37
