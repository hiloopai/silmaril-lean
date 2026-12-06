module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

/-! # Proofs: `collectEnv` on the operator-tree template succeeds with no globals -/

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

theorem collectEnv_treeAst_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ types env0, collectEnv (flattenConditionals (treeAst t e)) = .ok (types, env0) ∧
      env0.globals = [] := by
  rw [flattenConditionals_of_hasConditionalField (m := treeAst t e) rfl]
  have h := collectEnv_treeAst_globals t e
  cases hc : collectEnv (treeAst t e) with
  | error _ => rw [hc] at h; cases h
  | ok r => rw [hc] at h; exact ⟨r.1, r.2, rfl, Except.ok.inj h⟩

theorem collectEnv_treeAst_owner (sel : Selection) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ types env, collectEnv (flattenSelected sel (treeAst t e)) = .ok (types, env) ∧
      { env with selection := sel }.globals = [] := by
  rw [flattenSelected_of_hasConditionalField sel (m := treeAst t e) rfl,
    ← flattenConditionals_of_hasConditionalField (m := treeAst t e) rfl]
  exact collectEnv_treeAst_noOwner t e

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv
