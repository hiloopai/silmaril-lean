module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82

def support : List Asserted.Source := [.slot 448]

def paths (r : Result) : Bool :=
  [(1543,[1271,1542]),(1542,[1535,1532]),(1535,[1533,1534]),(1532,[1530,1531]),
   (1533,[1478,1488]),(1534,[1488,1480]),(1530,[1488,1478]),(1531,[1478,1490]),
   (8078,[1543,8074]),(8079,[1271,8067])].all (fun (n,cs) => Guard13.childrenAt r.terms n cs) &&
  let headAt (n : Nat) key := (r.terms[n]?.map Node.key) == some key
  [1530,1531,1533,1534].all (fun n => headAt n (clockCmpKey "le")) &&
  [1535,1532].all (fun n => headAt n (boolConnectiveHead "and")) &&
  [1542,8079].all (fun n => headAt n (boolConnectiveHead "or")) &&
  [1543,8078].all (fun n => headAt n (eqKey boolSort))

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_,rows,_) := decode p wire | return false
  match rows.filter (fun r => 82 ≤ r.ordinal && r.ordinal ≤ 88) with
  | [⟨86,1543,.core .asserted⟩,⟨83,8070,.splitProp []⟩,⟨88,8075,.splitProp []⟩,
     ⟨87,8078,.splitProp []⟩,⟨85,8074,.mp 86 87⟩,⟨84,8068,.mp 85 88⟩,
     ⟨82,8079,.splitProp [83,84]⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Pnvi83.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  rewrite87 : r.table.lookup 87 = some ⟨8078,[],[]⟩
  row85 : r.table.lookup 85 = some ⟨8074,[],support⟩
  row84 : r.table.lookup 84 = some ⟨8068,[],support⟩
  clause : r.table.lookup 82 = some ⟨8079,[],support⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Pnvi83.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 87 = some ⟨8078,[],[]⟩ ∧ r.table.lookup 85 = some ⟨8074,[],support⟩ ∧
      r.table.lookup 84 = some ⟨8068,[],support⟩ ∧ r.table.lookup 82 = some ⟨8079,[],support⟩ then
    let ⟨p,w,a,b,c,d⟩ := h
    some ⟨earlier,p,w,a,b,c,d⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82
