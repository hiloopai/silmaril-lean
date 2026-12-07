module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131

def support : List Asserted.Source := [.slot 376, .slot 377]

def paths (r : Result) : Bool :=
  [(8047,[8046,8041]),(8046,[7573]),(8045,[1284,8044]),(8044,[8040])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs) &&
  meaning r.terms 8047 == some (coClockZeroTriangleClause (eventCtor "0")) &&
  meaning r.terms 8045 == some (coClockGtNotLeTerm (eventCtor "1")) &&
  meaning r.terms 8015 == some (notTerm (coClockDiffLE (eventCtor "1") (eventCtor "0")))

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  match rows.filter (fun r => 131 ≤ r.ordinal && r.ordinal ≤ 139) with
  | [⟨134,1284,.core .asserted⟩, ⟨139,1283,.core .asserted⟩, ⟨138,7573,.core (.symm 139)⟩,
     ⟨132,8043,.coClockSign 1186 1195⟩, ⟨135,8045,.coClockGtNotLe 1186⟩, ⟨133,8044,.mp 134 135⟩,
     ⟨137,8047,.coClockZeroTriangle 1195⟩, ⟨136,8041,.splitProp [137,138]⟩,
     ⟨131,8015,.splitProp [132,133,136]⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : CoClock132.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  triangle : r.table.lookup 137 = some ⟨8047,[],[]⟩
  greater : r.table.lookup 135 = some ⟨8045,[],[]⟩
  positive : r.table.lookup 133 = some ⟨8044,[],[.slot 377]⟩
  nonpositive : r.table.lookup 136 = some ⟨8041,[],[.slot 376]⟩
  clause : r.table.lookup 131 = some ⟨8015,[],support⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← CoClock132.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 137 = some ⟨8047,[],[]⟩ ∧ r.table.lookup 135 = some ⟨8045,[],[]⟩ ∧
      r.table.lookup 133 = some ⟨8044,[],[.slot 377]⟩ ∧ r.table.lookup 136 = some ⟨8041,[],[.slot 376]⟩ ∧
      r.table.lookup 131 = some ⟨8015,[],support⟩ then
    let ⟨path,order,triangle,greater,pos,nonpos,clause⟩ := h
    some ⟨earlier,path,order,triangle,greater,pos,nonpos,clause⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131
