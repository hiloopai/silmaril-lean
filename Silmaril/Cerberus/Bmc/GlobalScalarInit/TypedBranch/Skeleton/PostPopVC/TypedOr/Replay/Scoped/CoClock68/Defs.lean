module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event54Frontier.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68

open Silmaril.Logic.Smt (SE)

def compareTerm (a b : SE) : SE := clockCmp "le"
  (intBinTerm "add" (coClockTerm a) (intBinTerm "mul" (intLitTerm "-1") (coClockTerm b)))
  (intLitTerm "0")

def paths (r : Result) : Bool :=
  [(1186,[667]),(1195,[670]),(7999,[272,1195]),(8000,[1186,7999]),(8001,[8000,17]),
   (8004,[4780,7662,7667,8001,8002,8003]),(8005,[8004,2129]),(8006,[8005,8004,2129]),
   (8007,[8004]),(8008,[8007,4780,7662,7667,8001,8002,8003])].all
    (fun (k, cs) => Guard13.childrenAt r.terms k cs)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  match rows.filter (fun row => [68,71].contains row.ordinal) with
  | [⟨68,8006,.splitProp []⟩, ⟨71,8008,.splitProp []⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Event54Frontier.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  exactComparison : meaning r.terms 8001 = some (compareTerm (eventCtor "1") (eventCtor "0"))
  row68 : r.table.lookup 68 = some ⟨8006,[],[]⟩
  row71 : r.table.lookup 71 = some ⟨8008,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Event54Frontier.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      meaning r.terms 8001 = some (compareTerm (eventCtor "1") (eventCtor "0")) ∧
      r.table.lookup 68 = some ⟨8006,[],[]⟩ ∧ r.table.lookup 71 = some ⟨8008,[],[]⟩ then
    let ⟨p,w,c,a,b⟩ := h
    some ⟨earlier,p,w,c,a,b⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68
