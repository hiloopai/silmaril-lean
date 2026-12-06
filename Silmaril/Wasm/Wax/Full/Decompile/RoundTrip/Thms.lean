module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

theorem singleI32Const_inhabited : SingleI32Const singleI32Const := rfl

theorem sourcePrefix_of_stages (m : Wasm.Module) (d : Module Loc) (s : String) (p : Module Loc)
    (hd : Convert.decompile m = .ok d) (hr : Render.render d = .ok s)
    (hp : Full.parseString s = .ok p) :
    sourcePrefix m = .ok p := by
  unfold sourcePrefix
  rw [hd, hr, hp]

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
