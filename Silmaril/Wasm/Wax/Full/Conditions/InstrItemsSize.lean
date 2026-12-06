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
  rw [Instr.mk.sizeOf_spec, InstrDesc.block.sizeOf_spec]
  omega

theorem instr_block_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.block label typ block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_block_payload_sizeOf_lt label typ block info hints)

theorem instr_tryTable_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (catches : List Catch) (block : Located (List (Instr Loc)))
    (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.tryTable label typ catches block) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.tryTable.sizeOf_spec]
  omega

theorem instr_tryTable_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (catches : List Catch) (block : Located (List (Instr Loc)))
    (info : Loc) (hints : Hints) {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.tryTable label typ catches block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_tryTable_payload_sizeOf_lt label typ catches block info hints)

theorem option_located_list_mem_sizeOf_lt {α : Type} [SizeOf α]
    (block : Option (Located (List α))) {a : α}
    (h : a ∈ (block.map (·.desc)).getD []) :
    sizeOf a < sizeOf block := by
  cases block with
  | none => simp at h
  | some block =>
    simpa [Nat.add_comm] using Nat.lt_succ_of_lt (located_list_mem_sizeOf_lt block h)

theorem option_some_sizeOf_lt {α : Type} [SizeOf α] (x : α) :
    sizeOf x < sizeOf (some x) := by
  change sizeOf x < (some x)._sizeOf_1
  rw [Option._sizeOf_1.eq_1]
  simp

theorem instr_loop_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints) :
    sizeOf block < sizeOf (Instr.mk (.loop label typ block) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.loop.sizeOf_spec]
  omega

theorem instr_loop_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (block : Located (List (Instr Loc))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ block.desc) :
    sizeOf i < sizeOf (Instr.mk (.loop label typ block) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt block h)
    (instr_loop_payload_sizeOf_lt label typ block info hints)

theorem instr_if_then_payload_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) :
    sizeOf thenBlock <
      sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) := by
  rw [Instr.mk.sizeOf_spec, InstrDesc.if_.sizeOf_spec]
  omega

theorem instr_if_then_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ thenBlock.desc) :
    sizeOf i < sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) :=
  Nat.lt_trans (located_list_mem_sizeOf_lt thenBlock h)
    (instr_if_then_payload_sizeOf_lt label typ cond thenBlock elseBlock info hints)

theorem instr_if_else_child_sizeOf_lt (label : Option Label) (typ : FuncType)
    (cond : Instr Loc) (thenBlock : Located (List (Instr Loc)))
    (elseBlock : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints)
    {i : Instr Loc} (h : i ∈ (elseBlock.map (·.desc)).getD []) :
    sizeOf i < sizeOf (Instr.mk (.if_ label typ cond thenBlock elseBlock) info hints) := by
  cases elseBlock with
  | none => simp at h
  | some elseBlock =>
    have hi := located_list_mem_sizeOf_lt elseBlock h
    have hp : sizeOf elseBlock <
        sizeOf (Instr.mk (.if_ label typ cond thenBlock (some elseBlock)) info hints) := by
      rw [Instr.mk.sizeOf_spec, InstrDesc.if_.sizeOf_spec]
      have hs := option_some_sizeOf_lt elseBlock
      omega
    exact Nat.lt_trans hi hp

end Silmaril.Wasm.Wax.Full.Conditions
