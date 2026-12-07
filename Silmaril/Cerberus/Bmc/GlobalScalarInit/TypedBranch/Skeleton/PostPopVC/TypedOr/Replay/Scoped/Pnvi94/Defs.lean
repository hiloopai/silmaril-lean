module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94

open Silmaril.Logic.Smt

def aliasTerm : SE := .list [pnviSort,.list [.atom "uf",.atom "x3f5f343833213731",.list [],pnviSort],.list []]

def paths (r : Result) : Bool :=
  [(173,634),(407,1339),(413,1359)].all (fun (slot,ref) => Asserted.sourceRef r.packet (.slot slot) == some ref) &&
  (r.terms[294]?.map Node.expanded) == some aliasTerm &&
  [(634,[294,631]),(1339,[1337,1338]),(1338,[631]),(1359,[1355,1358]),(1358,[1357]),
   (1357,[1356,145]),(1356,[1338]),(8080,[294]),(8081,[8080]),(8082,[272,8081]),
   (8083,[1478,8082]),(8084,[8083,17]),(8085,[8084]),(8086,[1488,8082]),(8087,[8086,17]),
   (8088,[8087]),(8089,[8085,8088,8058]),(8090,[1488,8081]),(8091,[8090]),(8092,[8091,8087]),
   (8093,[8081]),(8094,[8080,8093]),(8095,[8093]),(8096,[8081,8095]),(8097,[8095,8081])].all
    (fun (n,kids) => Guard13.childrenAt r.terms n kids)

/-- Retain exact local declaration anchors; the `kids` of the application
itself contain only its semantic operand. Restrict the audit to this
cut's references so later independently checked extensions can add sites. -/
def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some [.list [_,_,.list (.atom "terms" :: ts),_]] := readForms wire.data.toList | return false
  let access := ts.filter fun
    | .list (.atom tag :: .atom ref :: _) =>
        ["pnvi-pointer-address","pnvi-address-index","pnvi-address-ctor"].contains tag &&
        ["8080","8081","8093","8095"].contains ref
    | _ => false
  let some (_,rows,_) := decode p wire | return false
  match rows.filter (fun r => [94,96,105,106,107].contains r.ordinal) with
  | [⟨94,8089,.pnviDifferenceOrder 1478 1488 8081⟩,⟨96,8092,.pnviIndexTriangleLE 1488 8081⟩,
     ⟨105,8094,.pnviAddressEta 8080⟩,⟨107,8096,.pnviAddressIndexCtor 8081⟩,⟨106,8097,.core (.symm 107)⟩] =>
    return access == [.list [.atom "pnvi-pointer-address",.atom "8080",.atom "1338",.atom "294"],
      .list [.atom "pnvi-address-index",.atom "8081",.atom "1356",.atom "8080"],
      .list [.atom "pnvi-address-ctor",.atom "8093",.atom "1358",.atom "8081"],
      .list [.atom "pnvi-address-index",.atom "8095",.atom "1356",.atom "8093"]]
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Pnvi82.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  row94 : r.table.lookup 94 = some ⟨8089,[],[]⟩
  row96 : r.table.lookup 96 = some ⟨8092,[],[]⟩
  row105 : r.table.lookup 105 = some ⟨8094,[],[]⟩
  row107 : r.table.lookup 107 = some ⟨8096,[],[]⟩
  row106 : r.table.lookup 106 = some ⟨8097,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Pnvi82.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 94 = some ⟨8089,[],[]⟩ ∧ r.table.lookup 96 = some ⟨8092,[],[]⟩ ∧
      r.table.lookup 105 = some ⟨8094,[],[]⟩ ∧ r.table.lookup 107 = some ⟨8096,[],[]⟩ ∧
      r.table.lookup 106 = some ⟨8097,[],[]⟩ then
    let ⟨p,w,a,b,c,d,e⟩ := h
    some ⟨earlier,p,w,a,b,c,d,e⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94
