module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: `collectEnv` on the operator-tree template gives no globals -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Lower

private theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

/-- Names are rewritten first: `s!"t_{i}"` does not unfold across the module boundary. -/
theorem collectEnv_treeAst_globals (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (collectEnv (treeAst t e)).map (·.2.globals) = .ok [] := by
  cases t <;> simp only [treeAst, treeField, typeName_zero, funcName_zero, localName_zero,
    localName_one] <;> with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv
