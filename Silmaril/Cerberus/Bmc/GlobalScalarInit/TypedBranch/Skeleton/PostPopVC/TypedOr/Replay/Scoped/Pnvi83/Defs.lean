module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83

/-- The asserted frontier of the location test, not computed support for 81. -/
def frontier (r : Result) : Bool :=
  [(86,1543,448),(102,1336,406),(114,1339,407),(126,1354,412)].all (fun (ord,ref,slot) =>
    Asserted.sourceRef r.packet (.slot slot) == some ref && r.table.lookup ord == some ⟨ref,[],[.slot slot]⟩)

def paths (r : Result) : Bool :=
  [(1478,[1337]),(1488,[1334]),(1480,[1355]),(1490,[1350]),
   (8048,[272,1488]),(8049,[1478,8048]),(8050,[8049,17]),(8058,[8049,17]),
   (8052,[272,1480]),(8053,[1488,8052]),(8054,[8053,17]),
   (8060,[272,1490]),(8061,[1478,8060]),(8062,[8061,17]),
   (8051,[8050]),(8055,[8054]),(8056,[8051,8055]),(8057,[8056]),(8059,[8058]),(8063,[8062]),
   (8064,[8059,8063]),(8065,[8064]),(8066,[8057,8065]),(8067,[8066]),(8068,[1271,8066]),(8069,[8068]),
   (8070,[1271,8067,8069]),(8071,[8050,8054]),(8072,[8058,8062]),(8073,[8071,8072]),
   (8074,[1271,8073]),(8075,[8074,8068]),(8076,[8066,8064]),(8077,[8065,8059,8063])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs) &&
  ([(8050,"le"),(8054,"le"),(8058,"ge"),(8062,"le")].all fun (n,k) =>
    (r.terms[n]?.map Node.key) == some (clockCmpKey k)) &&
  let headAt (n : Nat) key := (r.terms[n]?.map Node.key) == some key
  let notKey := Silmaril.Logic.Smt.SE.list [.atom "op",.atom "not",.list [boolSort],boolSort]
  [8051,8055,8057,8059,8063,8065,8067,8069].all (fun n => headAt n notKey) &&
  [8056,8064,8066,8070,8073,8076,8077].all (fun n => headAt n (boolConnectiveHead "or")) &&
  [8071,8072].all (fun n => headAt n (boolConnectiveHead "and")) &&
  [8068,8074,8075].all (fun n => headAt n (eqKey boolSort)) &&
  [1478,1488,1480,1490].all (fun n => headAt n pnviIndexKey) &&
  Guard13.childrenAt r.terms 1271 [670,667] &&
  headAt 1271 (.list [.atom "uf",.atom "x73616d655f6c6f6321313534",.list [eventSort,eventSort],boolSort])

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_,rows,_) := decode p wire | return false
  match rows.filter (fun r => [83,88,90,92].contains r.ordinal) with
  | [⟨83,8070,.splitProp []⟩,⟨88,8075,.splitProp []⟩,⟨90,8076,.splitProp []⟩,⟨92,8077,.splitProp []⟩] =>
      return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : CoClock131.Linked r wire sidecar
  exactFrontier : frontier r = true
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  def83 : r.table.lookup 83 = some ⟨8070,[],[]⟩
  rewrite88 : r.table.lookup 88 = some ⟨8075,[],[]⟩
  def90 : r.table.lookup 90 = some ⟨8076,[],[]⟩
  def92 : r.table.lookup 92 = some ⟨8077,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← CoClock131.link r wire sidecar
  if h : frontier r = true ∧ paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 83 = some ⟨8070,[],[]⟩ ∧ r.table.lookup 88 = some ⟨8075,[],[]⟩ ∧
      r.table.lookup 90 = some ⟨8076,[],[]⟩ ∧ r.table.lookup 92 = some ⟨8077,[],[]⟩ then
    let ⟨f,p,w,a,b,c,d⟩ := h
    some ⟨earlier,f,p,w,a,b,c,d⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83
