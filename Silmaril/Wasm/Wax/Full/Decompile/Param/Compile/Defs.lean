module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

/-! # The resolve-and-project stage of `RoundTrip.compileCore`

`resolveToCore` is the part of `RoundTrip.compileCore` after lowering: `Resolve.module_` with
default options, then `Bridge.toCoreModule`. It has the same sequencing and the same error
message, so `RoundTrip.compileCore p` is `Lower.lowerModule p >>= resolveToCore`
(`compileCore_eq`, definitionally). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `Resolve.module_ {}` then the Core projection, as in `RoundTrip.compileCore`. -/
def resolveToCore (t : Target.Text.Module) : Except String Silmaril.Wasm.Module := do
  let o ← Resolve.module_ {} t
  match Bridge.toCoreModule o.payload with
  | .ok (w, _) => pure w
  | .error _ => throw "resolved module is outside the Core projection"

end Silmaril.Wasm.Wax.Full.Decompile.Param
