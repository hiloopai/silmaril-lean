module

public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstReloc

/-! # Relocation inversion for the constant templates

These theorems invert location erasure (`relocInstr`, `relocValType`, …) on the location-free parts of
the decompiler's constant templates. Each shows that a node relocating to a given template node
is that node, with only its locations free.

* `hints_inv`: hints that relocate to `{}` are `{}`.
* `valType_inv`, `funcType_inv`, `subType_inv`: on a numeric result type `t0` (`i32`, `i64`, `f32`,
  `f64`), as a value type, as the signature `() → t0`, and as the final function subtype of `t0`.
* `int_inv`, `neg_inv`, `string_inv`: the literal `.int s`, the folded `-(.int s)`, and the string
  `.string none bs`. Each has empty hints and leaves every location free.

These are shared by the located constant drivers (`i32`, #8817; `i64`). They make no claim about
lowering.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc

open Silmaril.Wasm.Wax.Full

theorem hints_inv {l : Loc} {h : Hints} (H : relocHints l h = {}) : h = {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.hints_inv H

theorem valType_inv {l : Loc} {t t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64) (H : relocValType l t = t0) : t = t0 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.valType_inv h0 H

theorem funcType_inv {l : Loc} {s : FuncType} {t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64)
    (H : relocFuncType l s = ⟨[], [t0]⟩) : s = ⟨[], [t0]⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.funcType_inv h0 H

theorem subType_inv {l : Loc} {s : SubType} {t0 : ValType}
    (h0 : t0 = .i32 ∨ t0 = .i64 ∨ t0 = .f32 ∨ t0 = .f64)
    (H : relocSubType l s = ⟨.func ⟨[], [t0]⟩, none, true, none, none⟩) :
    s = ⟨.func ⟨[], [t0]⟩, none, true, none, none⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.subType_inv h0 H

theorem int_inv {l l' : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.int s) l' {}) : ∃ li, i = .mk (.int s) li {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.int_inv H

theorem neg_inv {l l1 l2 l3 : Loc} {i : Instr Loc} {s : String}
    (H : relocInstr l i = .mk (.unOp ⟨.neg, l1⟩ (.mk (.int s) l2 {})) l3 {}) :
    ∃ lo lop li, i = .mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li {})) lo {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.neg_inv H

theorem string_inv {l l' : Loc} {i : Instr Loc} {bs : List UInt8}
    (H : relocInstr l i = .mk (.string none bs) l' {}) : ∃ lv, i = .mk (.string none bs) lv {} :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstReloc.string_inv H

end Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc
