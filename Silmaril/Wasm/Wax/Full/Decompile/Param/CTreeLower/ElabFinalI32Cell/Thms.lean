module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabFinalI32Cell.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerElabFinalI32Cell

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Production final checking settles the freshly allocated numeric result cell `1` to i32
against the concrete return cell `0`, preserving the two-cell store shape. -/
theorem checkValues_number_to_i32 :
    ((checkValues (mkHooks {}) Loc.dummy #[1] #[0]).run {}).run
      { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] } } =
      .ok ((), { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell.checkValues_number_to_i32

theorem production_number_cell_get :
    ({ nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] } : Store).get 1 = .number :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell.production_number_cell_get

/-- The negation path has the same final store shape because unary negation preserves the numeric
cell allocated by its inner literal. -/
theorem checkValues_neg_number_to_i32 :
    ((checkValues (mkHooks {}) Loc.dummy #[1] #[0]).run {}).run
      { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] } } =
      .ok ((), { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell.checkValues_neg_number_to_i32

theorem refined_i32_cell_get :
    ({ nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } : Store).get 1 =
      .valtype ⟨.i32, none⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell.refined_i32_cell_get

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
