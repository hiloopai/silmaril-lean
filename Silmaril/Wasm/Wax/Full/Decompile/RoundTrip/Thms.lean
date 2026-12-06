module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

theorem singleI32Const_inhabited : SingleI32Const singleI32Const := rfl

theorem compileCore_of_stages (p : Module Loc) (t : Target.Text.Module) (o : Target.Output)
    (m : Wasm.Module) (l : Bridge.Layout)
    (hl : Lower.lowerModule p = .ok t) (hr : Resolve.module_ {} t = .ok o)
    (hb : Bridge.toCoreModule o.payload = .ok (m, l)) :
    compileCore p = .ok m := by
  unfold compileCore
  rw [hl, hr, hb]

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
