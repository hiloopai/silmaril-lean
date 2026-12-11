module

public import Silmaril.Logic.Lem.Datatype.Source.Expression.Defs

/-! # Build a source assignment from the types of the written expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Source.Expression
open Core Elaboration Adapter Reconstruction.Expression

variable {gs : List Adapter.Family} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {n : Nat} {qs : Fin n → Site ps} (r : Row gs ps.length) (ns : Namespace)
    (fs : Fields) (base : Option (Operand qs ls Γ r.layout.self))

/-- The proposed child types need not come from the elaborator. -/
structure Written (k : Fin fs.length) where
  type : Ty ps.length
  rhs : Operand qs ls Γ type
  source : rhs.source = (fs.get k).2
  order : rhs.index.val = base.toList.length + k.val

def planSlot (writes : ∀ k, Written r fs base k) (j : r.layout.Slot) :
    Check (Slot r ns fs base j) := do
  if h : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (r.key j) then
    match eq : base with
    | none => reject default "missing record field"
    | some old => return .keep old eq h
  let some k := (List.finRange fs.length).find? fun k => fieldKey ns (fs.get k).1 == some (r.key j)
    | reject default "missing record field"
  let ⟨a, rhs, src, order⟩ := writes k
  if key : fieldKey ns (fs.get k).1 = some (r.key j) then
    if ty : a = r.layout.arg j then
      return .write k key ⟨rhs.source, rhs.index, ty ▸ rhs.site⟩ src order
  reject (fs.get k).2.span "wrong record field or type"

def plan? (first : ∀ old ∈ base, old.index.val = 0) (count : n = base.toList.length + fs.length)
    (writes : ∀ k, Written r fs base k) : Option (Assignments r ns fs base) := do
  if ne : fs ≠ [] then
    let slots ← (Source.collect (planSlot r ns fs base writes)).toOption
    if ok : ((List.finRange _).filterMap fun j => (slots j).position).Perm (List.finRange fs.length) then
      return ⟨first, count, slots, ok, ne⟩
  none

end Silmaril.Logic.Lem.Datatype.Source.Expression
