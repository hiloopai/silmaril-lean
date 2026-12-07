module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferBind.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64OfferBind

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem offer_bind_none
    (offer : ElabM (Option TypedInstr × Unit)) (fallback : ElabM TypedInstr)
    (env : ModuleEnv) (st : State)
    (h : offer.run env st = .ok ((none, ()), st)) :
    (do
      let p ← offer
      match p.1 with
      | some r => pure r
      | none => fallback).run env st = fallback.run env st :=
  Proofs.Wasm.Wax.Full.Decompile.Param.offer_bind_none offer fallback env st h

end Silmaril.Wasm.Wax.Full.Decompile.Param
