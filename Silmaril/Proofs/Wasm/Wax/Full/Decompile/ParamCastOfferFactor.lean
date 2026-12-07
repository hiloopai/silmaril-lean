module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CastOfferFactor.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The extracted cast offer is definitionally the original production loop and fallback. -/
theorem castOfferWith_eq_original (cfg : Config) (hooks : Hooks) (i : Instr Loc)
    (fallback : ElabM TypedInstr) :
    (do
      for l in cfg.lanes do
        if let some r ← l.run hooks i then return r
      fallback) = castOfferWith cfg hooks i fallback := by
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
