module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event46.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52

open Silmaril.Logic.Smt (SE)

def test (i : String) : SE := eventTester i Event46.rfEvent
def clause : SE := boolConnective "or" [test "1",test "3",test "4"]

def locals : Context := [(310,7611),(344,7597),(345,7613)]

/-- The finite carrier premise is on the *same interpreted RF-inverse
application*, not on Boolean values assigned to its tester occurrences. -/
def InRange (m : Model) : Prop := eventDenote m Event46.rfEvent < 6

/-- Open native predecessors. No assertion support, additional locals, or
proof of these predecessors is inferred from the sidecar. Each premise is
required under the three exact locals discharged at node 52. -/
structure FrontierHolds (ns : Array Node) (m : Model) : Prop where
  at54 : locals.Holds ns m → Replay.Holds ns m 7602
  at311 : locals.Holds ns m → Replay.Holds ns m 7605
  at346 : locals.Holds ns m → Replay.Holds ns m 7608

def sidecarText : String := "(typed-or-event-coverage-v1\n(operand 1022)\n(lemma 52 7614 53)\n\
  (conflict 53 114 54 310 311 344 345 346)\n\
  (frontier 54 7602 7601 55)\n(local 310 7611 7610)\n(frontier 311 7605 7604 312)\n\
  (local 344 7597 7596)\n(local 345 7613 7612)\n(frontier 346 7608 7607 347))\n"

def paths (r : Result) : Bool :=
  [(7601,[1022]),(7610,[1022]),(7604,[1022]),(7596,[1022]),(7612,[1022]),(7607,[1022]),
   (7602,[7601]),(7611,[7610]),(7605,[7604]),(7597,[7596]),(7613,[7612]),(7608,[7607]),
   (7614,[7610,7596,7612])].all (fun (k, kids) => Guard13.childrenAt r.terms k kids)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e,f] := rows.filter (fun r => [56,313,348,310,344,345].contains r.ordinal) | return false
  match a,b,c,d,e,f with
  | ⟨56,7603,.eventTesterReflect 0 1022 670 7601 1937 7602⟩,
    ⟨313,7606,.eventTesterReflect 2 1022 664 7604 1853 7605⟩,
    ⟨348,7609,.eventTesterReflect 5 1022 655 7607 1716 7608⟩,
    ⟨310,7611,.boolHypothesis⟩, ⟨344,7597,.boolHypothesis⟩, ⟨345,7613,.boolHypothesis⟩ => return true
  | _,_,_,_,_,_ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Event46.Linked r wire
  nativeShape : sidecar.data = sidecarText.toUTF8.data
  distinctLanes : ([52,53,54,311,346].all fun i => (r.table.lookup i).isNone) = true
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  leaf0 : r.table.lookup 56 = some ⟨7603,[],[]⟩
  leaf2 : r.table.lookup 313 = some ⟨7606,[],[]⟩
  leaf5 : r.table.lookup 348 = some ⟨7609,[],[]⟩
  hyp1 : r.table.lookup 310 = some ⟨7611,[(310,7611)],[]⟩
  hyp3 : r.table.lookup 344 = some ⟨7597,[(344,7597)],[]⟩
  hyp4 : r.table.lookup 345 = some ⟨7613,[(345,7613)],[]⟩
  neg0 : meaning r.terms 7602 = some (notTerm (test "0"))
  neg1 : meaning r.terms 7611 = some (notTerm (test "1"))
  neg2 : meaning r.terms 7605 = some (notTerm (test "2"))
  neg3 : meaning r.terms 7597 = some (notTerm (test "3"))
  neg4 : meaning r.terms 7613 = some (notTerm (test "4"))
  neg5 : meaning r.terms 7608 = some (notTerm (test "5"))
  bottom : meaning r.terms 114 = some falseTerm
  result : meaning r.terms 7614 = some clause

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Event46.link r wire
  if h : sidecar.data = sidecarText.toUTF8.data ∧
      ([52,53,54,311,346].all fun i => (r.table.lookup i).isNone) = true ∧
      paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 56 = some ⟨7603,[],[]⟩ ∧ r.table.lookup 313 = some ⟨7606,[],[]⟩ ∧
      r.table.lookup 348 = some ⟨7609,[],[]⟩ ∧
      r.table.lookup 310 = some ⟨7611,[(310,7611)],[]⟩ ∧ r.table.lookup 344 = some ⟨7597,[(344,7597)],[]⟩ ∧
      r.table.lookup 345 = some ⟨7613,[(345,7613)],[]⟩ ∧
      meaning r.terms 7602 = some (notTerm (test "0")) ∧ meaning r.terms 7611 = some (notTerm (test "1")) ∧
      meaning r.terms 7605 = some (notTerm (test "2")) ∧ meaning r.terms 7597 = some (notTerm (test "3")) ∧
      meaning r.terms 7613 = some (notTerm (test "4")) ∧ meaning r.terms 7608 = some (notTerm (test "5")) ∧
      meaning r.terms 114 = some falseTerm ∧ meaning r.terms 7614 = some clause then
    let ⟨s,e,p,w,a,b,c,d,f,g,n0,n1,n2,n3,n4,n5,z,o⟩ := h
    some ⟨earlier,s,e,p,w,a,b,c,d,f,g,n0,n1,n2,n3,n4,n5,z,o⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52
