module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64OfferBind.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- An offered `(Option TypedInstr × Unit)` result is substituted before the fallback bind.
The equation keeps both the offered value and the resulting state explicit. -/
theorem offer_bind_none
    (offer : ElabM (Option TypedInstr × Unit)) (fallback : ElabM TypedInstr)
    (env : ModuleEnv) (st : State)
    (h : offer.run env st = .ok ((none, ()), st)) :
    (do
      let p ← offer
      match p.1 with
      | some r => pure r
      | none => fallback).run env st = fallback.run env st := by
  simp only [ReaderT.run, ReaderT.bind, StateT.bind, bind]
  have h' : offer env st = .ok ((none, ()), st) := h
  rw [h']
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
