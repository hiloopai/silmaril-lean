module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13

open Silmaril.Logic.Smt (SE)
open Installed (scalar)

def guardTerm : SE := scalar boolSort "x5f3438385f35343521313036"
def edgePointer : SE := scalar pnviSort "x5f3530325f35343621313037"
def targetPointer : SE := Parent1281.Native.aliasTerm
def edgeLoaded : SE := scalar loadedSort "x5f3530335f35343721313038"
def literal23 : SE := .list [intSort,.list [.atom "int-lit",.atom "23"],.list []]
def pointerEq := eqTerm pnviSort edgePointer targetPointer
def loadedEq := eqTerm loadedSort edgeLoaded (specifiedTerm literal23)
def orTerm (x y : SE) : SE :=
  .list [boolSort,.list [.atom "op",.atom "or",.list [boolSort,boolSort],boolSort],.list [x,y]]
def installed : SE := orTerm (notTerm guardTerm) (andTerm [pointerEq,loadedEq])
def denied : SE := notTerm (orTerm (notTerm pointerEq) (notTerm loadedEq))
def result : SE := orTerm (notTerm guardTerm) denied

def childrenAt (nodes : Array Node) (ref : Nat) (kids : List Nat) : Bool :=
  (nodes[ref]?.map (·.kids)) == some kids

def operands (r : Result) : Bool :=
  [(411,[359,410]), (359,[298]), (410,[407,409]), (407,[406,294]), (409,[364,408]),
   (408,[221])].all (fun (ref,kids) => childrenAt r.packet.nodes ref kids) &&
  [(7591,[411,7590]), (7590,[359,7589]), (7589,[7588]), (7588,[7586,7587]), (7586,[407]),
   (7587,[409])].all (fun (ref,kids) => childrenAt r.terms ref kids)

def replayWiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, goal) := decode p wire | return false
  let [at14,at15,at13] := rows.filter (fun r => [13,14,15].contains r.ordinal) | return false
  match at14, at15, at13 with
  | ⟨14,411,.core .asserted⟩, ⟨15,7591,.propositional []⟩, ⟨13,7590,.propositional [14,15]⟩ =>
      return goal == 13
  | _,_,_ => return false

structure Linked (r : Result) (wire : ByteArray) : Type where
  goal : r.goal = 13
  ref : r.ref = 7590
  support : r.sources = [.slot 130]
  sourceRef : Asserted.sourceRef r.packet (.slot 130) = some 411
  sourceTerm : meaning r.packet.nodes 411 = some installed
  resultTerm : meaning r.terms r.ref = some result
  rewriteTerm : meaning r.terms 7591 = some (eqTerm boolSort installed result)
  sourceEntry : r.table.lookup 14 = some ⟨411,[],[.slot 130]⟩
  rewriteEntry : r.table.lookup 15 = some ⟨7591,[],[]⟩
  sourceOperands : operands r = true
  wiring : replayWiring r.packet wire = true

def link (r : Result) (wire : ByteArray) : Option (Linked r wire) :=
  if h : r.goal = 13 ∧ r.ref = 7590 ∧ r.sources = [.slot 130] ∧
      Asserted.sourceRef r.packet (.slot 130) = some 411 ∧ meaning r.packet.nodes 411 = some installed ∧
      meaning r.terms r.ref = some result ∧ meaning r.terms 7591 = some (eqTerm boolSort installed result) ∧
      r.table.lookup 14 = some ⟨411,[],[.slot 130]⟩ ∧ r.table.lookup 15 = some ⟨7591,[],[]⟩ ∧
      operands r = true ∧ replayWiring r.packet wire = true then
    let ⟨goal,ref,sources,sourceRef,source,result,rewrite,a,b,paths,wiring⟩ := h
    some ⟨goal,ref,sources,sourceRef,source,result,rewrite,a,b,paths,wiring⟩
  else none

/-- The exact two equations in the installed conjunction, interpreted together. -/
def Bindings (m : Model) : Prop := pnviDenote m edgePointer = pnviDenote m targetPointer ∧
  loadedDenote m edgeLoaded = .specified 23

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard13
