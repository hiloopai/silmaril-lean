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

theorem list_mem_sizeOf_lt {α : Type} [SizeOf α] {a : α} {xs : List α}
    (h : a ∈ xs) : sizeOf a < sizeOf xs :=
  List.sizeOf_lt_of_mem h

theorem located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Located (List α)) {a : α} (h : a ∈ block.desc) :
    sizeOf a < sizeOf block :=
  Nat.lt_trans (list_mem_sizeOf_lt h) (located_desc_sizeOf_lt block)

theorem option_located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Option (Located (List α))) {a : α}
    (h : a ∈ (block.map (·.desc)).getD []) :
    sizeOf a < sizeOf block := by
  cases block with
  | none => simp at h
  | some block =>
    simpa [Nat.add_comm] using Nat.lt_succ_of_lt (located_list_mem_sizeOf_lt block h)

end Silmaril.Wasm.Wax.Full.Conditions
