module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.ElabCheckValues.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeLowerElabCheckValues

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Final i32 result checking succeeds when the produced and return cells are concrete i32 roots. -/
theorem checkValues_i32_stage :
    ((checkValues (mkHooks {}) Loc.dummy #[0] #[1]).run {}).run
      { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } } =
      .ok ((), { store := { nodes := #[.root (.valtype ⟨.i32, none⟩), .root (.valtype ⟨.i32, none⟩)] } }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeLowerElabCheckValues.checkValues_i32_stage

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower
