module

import Silmaril.Wasm.Wax.Full.CoreWat.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable evidence and kernel frontier for the `compileWat` singleton

The `#guard`s run in Lean's interpreter at elaboration time: they are **executable evidence** for
the staged hypotheses `Task.compileWatSingleton` and `Task.bridgeSingleton`, not kernel proofs.
Kernel frontier: the front end (`parseBytes`, `specialize`, `openConds`) reduces in the kernel
from a `module` file (`frontEnd_singleton`, whose proof needs `import all Init.Data.Range.Basic`
for `Std.Legacy.Range.forIn'`); the first opaque function on both the `compileWat` and the Bridge
path is `Lower.lowerFields` (`partial def`, reached through `Lower.lowerModule` →
`lowerModuleAll`); see #8417 for the lowering lane's work. -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/- Executable evidence (interpreter, not kernel). -/
-- The source is the decompiler profile's rendering of `singleI32Const`.
#guard match Decompile.Convert.decompile singleI32Const with
  | .ok d => (match Render.render d with | .ok s => s == singletonSrc | .error _ => false)
  | .error _ => false
-- `Task.compileWatSingleton`.
#guard (Pipeline.compileWat {} .plain singletonSrc.toUTF8).toOption == some singletonWat
-- `Task.bridgeSingleton`, checked with the decompiler profile's exact recognizer.
#guard ((bridgeProjection singletonSrc).toOption.map isSingleI32Const) == some true
-- The text-side reading agrees with the recognizer too (also a kernel theorem).
#guard ((textCore singletonWat).map isSingleI32Const) == some true

end Silmaril.Wasm.Wax.Full.CoreWat.Tests
