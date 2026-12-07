module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock70.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140

def support : List Asserted.Source := [.slot 1002]

def paths (r : Result) : Bool :=
  Asserted.sourceRef r.packet (.slot 1002) == some 5811 &&
  [(5808,[1195,1186]),(5809,[5808,5764,5759,1271]),(5810,[5809,1190,1181]),(5811,[2129,5810]),
   (8015,[8001]),(8016,[8015,5764,5759,1271,1190,1181]),(8017,[2129,8016]),(8018,[5811,8017]),
   (8026,[8005]),(8036,[8035]),(8039,[8036,8026])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs) &&
  meaning r.terms 5808 == some (clockCmp "lt" (coClockTerm (eventCtor "0")) (coClockTerm (eventCtor "1"))) &&
  meaning r.terms 8015 == some (notTerm (coClockDiffLE (eventCtor "1") (eventCtor "0")))

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  match rows.filter (fun r => 140 ≤ r.ordinal && r.ordinal ≤ 161) with
  | [⟨145,5811,.core .asserted⟩, ⟨146,8018,.splitProp []⟩, ⟨144,8017,.mp 145 146⟩,
     ⟨149,8019,.splitProp []⟩, ⟨150,8020,.splitProp []⟩,
     ⟨148,8021,.boolCongr [none,some 149,some 150,none,none,none]⟩, ⟨147,8022,.splitProp [148]⟩,
     ⟨143,8017,.mp 144 147⟩, ⟨155,8023,.splitProp []⟩, ⟨154,8023,.core (.transTwo 148 155)⟩,
     ⟨153,8025,.splitProp [154]⟩, ⟨156,8027,.splitProp []⟩, ⟨152,8028,.core (.transTwo 153 156)⟩,
     ⟨157,8029,.splitProp []⟩, ⟨151,8028,.core (.transTwo 152 157)⟩, ⟨142,8026,.mp 143 151⟩,
     ⟨158,8037,.splitProp []⟩, ⟨141,8036,.mp 142 158⟩, ⟨161,8038,.splitProp []⟩,
     ⟨160,8039,.splitProp [161]⟩, ⟨159,8039,.core (.transTwo 160 157)⟩, ⟨140,8026,.mp 141 159⟩] =>
      return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : CoClock70.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  row146 : r.table.lookup 146 = some ⟨8018,[],[]⟩
  original : r.table.lookup 145 = some ⟨5811,[],support⟩
  left : r.table.lookup 141 = some ⟨8036,[],support⟩
  right : r.table.lookup 159 = some ⟨8039,[],[]⟩
  clause : r.table.lookup 140 = some ⟨8026,[],support⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← CoClock70.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 146 = some ⟨8018,[],[]⟩ ∧ r.table.lookup 145 = some ⟨5811,[],support⟩ ∧
      r.table.lookup 141 = some ⟨8036,[],support⟩ ∧ r.table.lookup 159 = some ⟨8039,[],[]⟩ ∧
      r.table.lookup 140 = some ⟨8026,[],support⟩ then
    let ⟨p,w,t,a,l,b,c⟩ := h
    some ⟨earlier,p,w,t,a,l,b,c⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140
