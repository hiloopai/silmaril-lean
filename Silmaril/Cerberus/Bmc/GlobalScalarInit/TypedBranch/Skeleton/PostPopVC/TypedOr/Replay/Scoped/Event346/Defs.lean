module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346

def support : List Asserted.Source :=
  [.slot 919, .slot 588, .slot 396, .slot 1042, .slot 1258, .slot 292, .slot 399, .slot 402]

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  let [a,b,c,d,e,f,g,h] := rows.filter
    (fun row => [348,350,354,352,349,479,347,346].contains row.ordinal) | return false
  match a,b,c,d,e,f,g,h with
  | ⟨348,7609,.eventTesterReflect 5 1022 655 7607 1716 7608⟩,
    ⟨350,7661,.splitProp [351,64]⟩,
    ⟨354,7707,.splitProp [355,360]⟩,
    ⟨352,7658,.splitProp [353,354]⟩,
    ⟨349,7657,.splitProp [350,352]⟩,
    ⟨479,7607,.boolHypothesis⟩,
    ⟨347,114,.splitProp [348,349,479]⟩,
    ⟨346,7608,.dischargeNot 347⟩ => return true
  | _,_,_,_,_,_,_,_ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  self : Event311.Linked r wire sidecar
  wiringChecked : wiring r.packet wire = true
  disequality : r.table.lookup 349 = some ⟨7657,[],support⟩
  localTest : r.table.lookup 479 = some ⟨7607,[(479,7607)],[]⟩
  conflict : r.table.lookup 347 = some ⟨114,[(479,7607)],support⟩
  result : r.table.lookup 346 = some ⟨7608,[],support⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let self ← Event311.link r wire sidecar
  if h : wiring r.packet wire = true ∧
      r.table.lookup 349 = some ⟨7657,[],support⟩ ∧ r.table.lookup 479 = some ⟨7607,[(479,7607)],[]⟩ ∧
      r.table.lookup 347 = some ⟨114,[(479,7607)],support⟩ ∧ r.table.lookup 346 = some ⟨7608,[],support⟩ then
    let ⟨w,d,l,c,r⟩ := h
    some ⟨self,w,d,l,c,r⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346
