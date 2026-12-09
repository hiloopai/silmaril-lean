module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117

def paths (r : Result) : Bool :=
  [(8098,[1478,8081]),(8099,[8098]),(8100,[8099,8084]),(8101,[8083,17]),(8102,[8101]),
   (8103,[145,8081]),(8104,[272,8103]),(8105,[1490,8104]),(8106,[8105,17]),(8107,[8106]),
   (8108,[8102,8107,8062])].all (fun (n,cs) => Guard13.childrenAt r.terms n cs)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_,rows,_) := decode p wire | return false
  match rows.filter (fun r => [109,115,117].contains r.ordinal) with
  | [⟨109,8100,.pnviIndexTriangleGE 1478 8081⟩,⟨117,8108,.pnviOffsetOrder 1478 8081 1490⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Pnvi94.Linked r wire sidecar
  exactPaths : paths r = true
  exactWire : wiring r.packet wire = true
  row109 : r.table.lookup 109 = some ⟨8100,[],[]⟩
  row117 : r.table.lookup 117 = some ⟨8108,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Pnvi94.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 109 = some ⟨8100,[],[]⟩ ∧ r.table.lookup 117 = some ⟨8108,[],[]⟩ then
    some ⟨earlier,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117
