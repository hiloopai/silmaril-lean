module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121

def paths (r : Result) : Bool :=
  [(8109,[8099,8101]),(8110,[1490,8103]),(8111,[8110]),(8112,[8111,8106])].all
    (fun (n,cs) => Guard13.childrenAt r.terms n cs)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_,rows,_) := decode p wire | return false
  match rows.filter (fun r => [119,121].contains r.ordinal) with
  | [⟨119,8109,.pnviIndexTriangleLE 1478 8081⟩,⟨121,8112,.pnviOffsetTriangleGE 1490 8081⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Pnvi117.Linked r wire sidecar
  exactPaths : paths r = true
  exactWire : wiring r.packet wire = true
  row119 : r.table.lookup 119 = some ⟨8109,[],[]⟩
  row121 : r.table.lookup 121 = some ⟨8112,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Pnvi117.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 119 = some ⟨8109,[],[]⟩ ∧ r.table.lookup 121 = some ⟨8112,[],[]⟩ then
    some ⟨earlier,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121
