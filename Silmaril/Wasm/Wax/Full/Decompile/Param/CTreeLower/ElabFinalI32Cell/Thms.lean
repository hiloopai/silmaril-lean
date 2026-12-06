module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabFinalI32Cell.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerElabFinalI32Cell

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Production final checking settles the freshly allocated numeric result cell `1` to i32
against the concrete return cell `0`, preserving all state fields and replacing only the two-cell
store's numeric root. -/
theorem checkValues_number_to_i32 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i32, none⟩), .root .number] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabFinalI32Cell.checkValues_number_to_i32 cfg env loc s hs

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
