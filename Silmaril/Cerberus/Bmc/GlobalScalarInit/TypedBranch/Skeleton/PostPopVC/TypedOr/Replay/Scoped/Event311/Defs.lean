module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311

def support : List Asserted.Source := [.slot 396,.slot 523,.slot 402]

def paths (r : Result) : Bool :=
  [(396,1317),(523,1858),(402,1327)].all
    (fun (slot,k) => Asserted.sourceRef r.packet (.slot slot) == some k) &&
  [(1858,[1856,1857]),(1856,[1021,1021,1855]),(1857,[1720,1720]),(1720,[664]),
   (1853,[1022,664]),(1317,[1021,127]),(1715,[1327,1714])].all
    (fun (k, children) => Guard13.childrenAt r.packet.nodes k children) &&
  [(7616,[1853]),(7627,[1720,1720]),(7628,[7627]),(7629,[1857,7628]),
   (7630,[7627,127]),(7604,[1022]),(7605,[7604])].all
    (fun (k, children) => Guard13.childrenAt r.terms k children)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := rows.filter
      (fun row => [34,66,322,327,330,326,323,321,33,64,314,343,312,311,313].contains row.ordinal)
    | return false
  match a,b,c,d,e,f,g,h,i,j,k,l,m,n,o with
  | ⟨34,1317,.core .asserted⟩, ⟨66,1327,.core .asserted⟩, ⟨322,1858,.core .asserted⟩,
    ⟨313,7606,.eventTesterReflect 2 1022 664 7604 1853 7605⟩, ⟨64,1715,.propositional [65,66]⟩,
    ⟨327,7629,.clockLtNotLe⟩, ⟨330,7630,.clockLeRefl⟩, ⟨326,7635,.propositional [327,328]⟩,
    ⟨323,7640,.propositional [324,332]⟩, ⟨321,7638,.propositional [322,323]⟩,
    ⟨33,1021,.propositional [34,35]⟩, ⟨314,7616,.propositional [315,317]⟩,
    ⟨343,7604,.boolHypothesis⟩, ⟨312,114,.propositional [313,314,343]⟩,
    ⟨311,7605,.dischargeNot 312⟩ => return true
  | _,_,_,_,_,_,_,_,_,_,_,_,_,_,_ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  coverage : Event52.Linked r wire sidecar
  pathsChecked : paths r = true
  wiringChecked : wiring r.packet wire = true
  ltRewrite : r.table.lookup 327 = some ⟨7629,[],[]⟩
  leRewrite : r.table.lookup 330 = some ⟨7630,[],[]⟩
  disequality : r.table.lookup 314 = some ⟨7616,[],support⟩
  localTest : r.table.lookup 343 = some ⟨7604,[(343,7604)],[]⟩
  conflict : r.table.lookup 312 = some ⟨114,[(343,7604)],support⟩
  result : r.table.lookup 311 = some ⟨7605,[],support⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let coverage ← Event52.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 327 = some ⟨7629,[],[]⟩ ∧ r.table.lookup 330 = some ⟨7630,[],[]⟩ ∧
      r.table.lookup 314 = some ⟨7616,[],support⟩ ∧ r.table.lookup 343 = some ⟨7604,[(343,7604)],[]⟩ ∧
      r.table.lookup 312 = some ⟨114,[(343,7604)],support⟩ ∧ r.table.lookup 311 = some ⟨7605,[],support⟩ then
    let ⟨p,w,a,b,c,d,e,f⟩ := h
    some ⟨coverage,p,w,a,b,c,d,e,f⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311
