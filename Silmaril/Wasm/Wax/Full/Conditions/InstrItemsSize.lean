module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Conditions.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Conditions

open Silmaril.Wasm.Wax.Full

/-! Reusable wrapper and membership descent facts for a future total `instrItems` proof. -/

theorem located_desc_sizeOf_lt {α : Type} [SizeOf α] (x : Located α) :
    sizeOf x.desc < sizeOf x := by
  cases x
  simp
  omega

theorem located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Located (List α)) {a : α} (h : a ∈ block.desc) :
    sizeOf a < sizeOf block :=
  Nat.lt_trans (List.sizeOf_lt_of_mem h) (located_desc_sizeOf_lt block)

theorem option_located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Option (Located (List α))) {a : α}
    (h : a ∈ (block.map (·.desc)).getD []) :
    sizeOf a < sizeOf block := by
  cases block with
  | none => simp at h
  | some block =>
    simpa [Nat.add_comm] using Nat.lt_succ_of_lt (located_list_mem_sizeOf_lt block h)

theorem instrChildren_desc_sizeOf_lt (d : InstrDesc Loc) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ instrChildren d) :
    sizeOf i < sizeOf (Instr.mk d info hints) := by
  cases d <;> simp [instrChildren, List.mem_flatMap] at h ⊢ <;> omega

end Silmaril.Wasm.Wax.Full.Conditions
