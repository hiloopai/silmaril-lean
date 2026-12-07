module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event54Frontier

def support59 : List Asserted.Source := [.slot 394, .slot 402]

def paths (r : Result) : Bool :=
  [(7998,[7995,7664,7993]), (7995,[7994]), (7994,[7662,7615,7664,7993]),
   (7664,[1937]), (1937,[1022,670]), (7993,[2129]), (2129,[670,667]), (7601,[1022])].all
    (fun (k, children) => Guard13.childrenAt r.terms k children) &&
  Asserted.sourceRef r.packet (.slot 394) == some 1315 &&
  Asserted.sourceRef r.packet (.slot 402) == some 1327

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e,f,g] := rows.filter
    (fun row => [56,57,59,60,61,62,63].contains row.ordinal) | return false
  match a,b,c,d,e,f,g with
  | ⟨62,1315,.core .asserted⟩, ⟨56,7603,.eventTesterReflect 0 1022 670 7601 1937 7602⟩,
    ⟨57,7601,.boolHypothesis⟩, ⟨60,7996,.splitProp []⟩, ⟨63,7997,.splitProp []⟩,
    ⟨61,1190,.mp 62 63⟩, ⟨59,7998,.splitProp [60,61,64]⟩ => return true
  | _,_,_,_,_,_,_ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : Event346.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  tester : r.table.lookup 57 = some ⟨7601,[(57,7601)],[]⟩
  clause : r.table.lookup 59 = some ⟨7998,[],support59⟩
  openRows : ([54,55,58,67,68,71,162].all fun i => (r.table.lookup i).isNone) = true

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← Event346.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 57 = some ⟨7601,[(57,7601)],[]⟩ ∧
      r.table.lookup 59 = some ⟨7998,[],support59⟩ ∧
      ([54,55,58,67,68,71,162].all fun i => (r.table.lookup i).isNone) = true then
    let ⟨p,w,t,c,o⟩ := h
    some ⟨earlier,p,w,t,c,o⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event54Frontier
