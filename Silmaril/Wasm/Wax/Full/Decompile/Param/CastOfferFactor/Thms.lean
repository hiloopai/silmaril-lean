module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CastOfferFactor.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCastOfferFactor

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem castOfferWith_eq_original (cfg : Config) (hooks : Hooks) (i : Instr Loc)
    (fallback : ElabM TypedInstr) :
    (do
      for l in cfg.lanes do
        if let some r ← l.run hooks i then return r
      fallback) = castOfferWith cfg hooks i fallback :=
  Proofs.Wasm.Wax.Full.Decompile.Param.castOfferWith_eq_original cfg hooks i fallback

end Silmaril.Wasm.Wax.Full.Decompile.Param
