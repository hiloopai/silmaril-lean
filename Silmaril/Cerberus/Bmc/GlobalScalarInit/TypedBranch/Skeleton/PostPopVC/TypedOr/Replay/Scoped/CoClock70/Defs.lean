module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock70

def support : List Asserted.Source := [.slot 400, .slot 401, .slot 395, .slot 394]

def paths (r : Result) : Bool :=
  [(400,1322),(401,1324),(395,1316),(394,1315)].all
    (fun (slot,ref) => Asserted.sourceRef r.packet (.slot slot) == some ref) &&
  [(8009,[1316,1181]),(8011,[5759,8010]),(8013,[5764,8012]),(8014,[8007,4780,8001])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs)

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e,f,g] := rows.filter
    (fun row => [74,72,76,75,79,78,70].contains row.ordinal) | return false
  match a,b,c,d,e,f,g with
  | ⟨74,8009,.splitProp []⟩, ⟨72,1181,.mp 73 74⟩,
    ⟨76,8011,.splitProp []⟩, ⟨75,5759,.splitProp [76,77]⟩,
    ⟨79,8013,.splitProp []⟩, ⟨78,5764,.splitProp [79,80]⟩,
    ⟨70,8014,.splitProp [71,72,61,75,78]⟩ => return true
  | _,_,_,_,_,_,_ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : CoClock68.Linked r wire sidecar
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  clause : r.table.lookup 70 = some ⟨8014,[],support⟩
  residual : ([69,81,131,140,162].all fun i => (r.table.lookup i).isNone) = true

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← CoClock68.link r wire sidecar
  if h : paths r = true ∧ wiring r.packet wire = true ∧ r.table.lookup 70 = some ⟨8014,[],support⟩ ∧
      ([69,81,131,140,162].all fun i => (r.table.lookup i).isNone) = true then
    let ⟨p,w,c,o⟩ := h
    some ⟨earlier,p,w,c,o⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock70
