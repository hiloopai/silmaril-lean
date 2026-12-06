module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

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

theorem instr_block_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.block label typ block) info hints) := by
  cases block
  simp [sizeOf]
  omega

theorem instr_block_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.block label typ block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_block_payload_sizeOf_lt label typ block info hints)

theorem option_located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Option (Located (List α))) {a : α}
    (h : a ∈ (block.map (·.desc)).getD []) :
    sizeOf a < sizeOf block := by
  cases block with
  | none => simp at h
  | some block =>
    simpa [Nat.add_comm] using Nat.lt_succ_of_lt (located_list_mem_sizeOf_lt block h)

end Silmaril.Wasm.Wax.Full.Conditions
