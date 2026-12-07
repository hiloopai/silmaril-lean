module

public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

/-! # Proofs: relocation inversion for the constant templates -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc

open Silmaril.Wasm.Wax.Full

theorem hints_inv {l : Loc} {h : Hints} (H : relocHints l h = {}) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  cases b <;> cases f <;> cases t <;> simp [relocHints] at H ⊢

theorem valType_inv {l : Loc} {t t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64) (H : relocValType l t = t0) : t = t0 := by
  rcases h0 with rfl | rfl | rfl | rfl <;> cases t <;> simp [relocValType] at H ⊢

theorem funcType_inv {l : Loc} {s : FuncType} {t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64)
    (H : relocFuncType l s = ⟨[], [t0]⟩) : s = ⟨[], [t0]⟩ := by
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, FuncType.mk.injEq, List.map_eq_nil_iff, List.map_eq_singleton_iff] at H
  obtain ⟨rfl, t, rfl, ht⟩ := H
  rw [valType_inv h0 ht]

theorem subType_inv {l : Loc} {s : SubType} {t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64)
    (H : relocSubType l s = ⟨.func ⟨[], [t0]⟩, none, true, none, none⟩) :
    s = ⟨.func ⟨[], [t0]⟩, none, true, none, none⟩ := by
  obtain ⟨c, sup, fin, d, ds⟩ := s
  simp only [relocSubType, SubType.mk.injEq, Option.map_eq_none_iff] at H
  obtain ⟨hc, rfl, rfl, rfl, rfl⟩ := H
  cases c <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hc
  rw [funcType_inv h0 hc]

theorem int_inv {l l' : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.int s) l' {}) : ∃ li, i = .mk (.int s) li {} := by
  obtain ⟨d, li, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.int.injEq] at hd
  subst hd
  exact ⟨li, by rw [hints_inv hh]⟩

theorem neg_inv {l l1 l2 l3 : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.unOp ⟨.neg, l1⟩ (.mk (.int s) l2 {})) l3 {}) :
    ∃ lo lop li, i = .mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li {})) lo {} := by
  obtain ⟨d, lo, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.unOp.injEq] at hd
  rename_i op a
  obtain ⟨ho, ha⟩ := hd
  obtain ⟨li, rfl⟩ := int_inv ha
  obtain ⟨od, lop⟩ := op
  simp only [relocLocated, Located.mk.injEq] at ho
  obtain ⟨rfl, -⟩ := ho
  exact ⟨lo, lop, li, by rw [hints_inv hh]⟩

theorem string_inv {l l' : Loc} {i : Instr Loc} {bs : List UInt8}
    (H : relocInstr l i = .mk (.string none bs) l' {}) : ∃ lv, i = .mk (.string none bs) lv {} := by
  obtain ⟨d, lv, h⟩ := i
  simp only [relocInstr, Instr.mk.injEq] at H
  obtain ⟨hd, -, hh⟩ := H
  cases d <;> simp only [relocDesc, reduceCtorEq, InstrDesc.string.injEq, Option.map_eq_none_iff] at hd
  obtain ⟨rfl, rfl⟩ := hd
  exact ⟨lv, by rw [hints_inv hh]⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc
