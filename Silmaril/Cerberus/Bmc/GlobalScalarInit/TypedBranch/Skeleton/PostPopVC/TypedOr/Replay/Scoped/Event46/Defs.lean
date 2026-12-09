module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Guard37.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event46

open Silmaril.Logic.Smt (SE)

def rfEvent : SE := .list [eventSort, .list [.atom "uf", .atom "x72665f696e7621313535",
  .list [eventSort],eventSort], .list [eventCtor "2"]]
def eqEvent := eqTerm eventSort rfEvent (eventCtor "3")
def testEvent := eventTester "3" rfEvent
def conclusion := Guard13.orTerm (notTerm testEvent) eqEvent

def paths (r : Result) : Bool :=
  [(1022,[664]),(664,[]),(661,[]),(1811,[1022,661])].all
    (fun (k, kids) => Guard13.childrenAt r.packet.nodes k kids) &&
  [(7596,[1022]),(7597,[7596]),(7598,[1811,7597]),(7599,[1811]),(7600,[7597,1811])].all
    (fun (k, kids) => Guard13.childrenAt r.terms k kids)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e] := rows.filter (fun r => [46,47,48,49,50].contains r.ordinal) | return false
  match a,b,c,d,e with
  | ⟨48,7598,.eventTesterReflect 3 1022 661 7596 1811 7597⟩, ⟨49,7599,.boolHypothesis⟩,
    ⟨50,7596,.boolHypothesis⟩, ⟨47,114,.propositional [48,49,50]⟩,
    ⟨46,7600,.dischargeTwo 47 49 50⟩ => return true
  | _,_,_,_,_ => return false

structure Linked (r : Result) (wire : ByteArray) where
  guard : Guard37.Linked r wire
  resultTerm : meaning r.terms 7600 = some conclusion
  reflectEntry : r.table.lookup 48 = some ⟨7598,[],[]⟩
  localNegative : r.table.lookup 49 = some ⟨7599,[(49,7599)],[]⟩
  localPositive : r.table.lookup 50 = some ⟨7596,[(50,7596)],[]⟩
  conflictEntry : r.table.lookup 47 = some ⟨114,[(49,7599),(50,7596)],[]⟩
  resultEntry : r.table.lookup 46 = some ⟨7600,[],[]⟩
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true

def link (r : Result) (wire : ByteArray) : Option (Linked r wire) := do
  let guard ← Guard37.link r wire
  if h : meaning r.terms 7600 = some conclusion ∧ r.table.lookup 48 = some ⟨7598,[],[]⟩ ∧
      r.table.lookup 49 = some ⟨7599,[(49,7599)],[]⟩ ∧ r.table.lookup 50 = some ⟨7596,[(50,7596)],[]⟩ ∧
      r.table.lookup 47 = some ⟨114,[(49,7599),(50,7596)],[]⟩ ∧ r.table.lookup 46 = some ⟨7600,[],[]⟩ ∧
      paths r = true ∧ wiring r.packet wire = true then
    let ⟨t,a,b,c,d,e,p,w⟩ := h
    some ⟨guard,t,a,b,c,d,e,p,w⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event46
