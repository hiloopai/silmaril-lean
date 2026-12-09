module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEntry.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

/-- The production function-entry lowering state for `treeSign t` binds both parameters to
themselves, innermost first: neither name is reserved or repeated, so `Namespace.add` keeps
them. -/
theorem lowerEntry_treeSign_locals (t : Silmaril.Wasm.IntType) :
    (Fragment.lowerEntry none (treeSign t).params).locals =
      [(Convert.localName 1, Convert.localName 1), (Convert.localName 0, Convert.localName 0)] := by
  simp only [treeSign, localName_zero, localName_one]
  cases t <;> decide +kernel

theorem lowerEntry_treeSign_lookup (t : Silmaril.Wasm.IntType) (k : Fin 2) :
    (Fragment.lowerEntry none (treeSign t).params).locals.lookup (Convert.localName k.val) =
      some (Convert.localName k.val) := by
  rw [lowerEntry_treeSign_locals]
  match k with
  | 0 => simp only [Fin.val_zero, localName_zero, localName_one]; decide
  | 1 => simp only [Fin.val_one, localName_zero, localName_one]; decide

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEntry
