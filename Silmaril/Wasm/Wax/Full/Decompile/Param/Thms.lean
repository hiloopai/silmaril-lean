module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs

@[expose] public section

/-! # The production decompiler on the parametric constant profile

`decompile_constI32` holds for **every** literal `b : BitVec 32`. The production
`Convert.decompile` returns `constAst b`, and the steps it runs reduce for a symbolic `b`:
- certified validation (`Input.ofModule`);
- typed expression recovery (`Stack.foldModule?`);
- the export-order check;
- type, function-field and module assembly.

The literal enters the result only through `Convert.intLit .i32 b`, whose readback in the compile
direction is `Decompile.Literal`.

The proof is kernel evaluation with every definition unfolded (`with_unfolding_all rfl`). It does
not depend on the value of `b`, and uses no fixture or `decide` over values. It is a decompile
equation only. Rendering, parsing and lowering of `constAst b` are separate stages; see
`docs/projects/wasm-wax-decompile.md`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Parametric decompile equation.** -/
theorem decompile_constI32 (b : BitVec 32) : Convert.decompile (constI32 b) = .ok (constAst b) := by
  with_unfolding_all rfl

theorem typeName_zero : Convert.typeName 0 = "t_0" := by
  simp only [Convert.typeName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem funcName_zero : Convert.funcName 0 = "f_0" := by
  simp only [Convert.funcName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
