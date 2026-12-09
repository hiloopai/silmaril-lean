module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabCheckValues.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabCheckValues

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

theorem checkValues_i32_stage :
    ((checkValues (mkHooks {}) Loc.dummy #[0] #[1]).run {}).run
      { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } } =
      .ok ((), { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) := by
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabCheckValues
