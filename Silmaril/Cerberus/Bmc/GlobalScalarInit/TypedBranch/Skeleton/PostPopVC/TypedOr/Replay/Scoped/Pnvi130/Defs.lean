module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130

open Silmaril.Logic.Smt

def paths (r : Result) : Bool :=
  [(8113,[8103]),(8114,[8113]),(8115,[8103,8114]),(8116,[8114,8103])].all
    (fun (n,cs) => Guard13.childrenAt r.terms n cs)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_,rows,_) := decode p wire | return false
  let some [.list [_,_,.list (.atom "terms" :: terms),_]] := readForms wire.data.toList | return false
  return (match rows.filter (fun r => [129,130].contains r.ordinal) with
    | [⟨130,8115,.pnviAddressIndexCtor 8103⟩,⟨129,8116,.core (.symm 130)⟩] => true
    | _ => false) && terms.contains (.list [.atom "pnvi-address-ctor", .atom "8113", .atom "1358", .atom "8103"]) &&
      terms.contains (.list [.atom "pnvi-address-index", .atom "8114", .atom "1356", .atom "8113"])

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Pnvi121.Linked r wire sidecar
  exactPaths : paths r = true
  exactWire : wiring r.packet wire = true
  row130 : r.table.lookup 130 = some ⟨8115,[],[]⟩
  row129 : r.table.lookup 129 = some ⟨8116,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Pnvi121.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 130 = some ⟨8115,[],[]⟩ ∧ r.table.lookup 129 = some ⟨8116,[],[]⟩ then
    some ⟨earlier,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130
