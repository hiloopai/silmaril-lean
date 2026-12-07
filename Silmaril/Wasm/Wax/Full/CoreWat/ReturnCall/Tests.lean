module

import Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall.Defs

/-! # Executable evidence for the `become` `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatReturnCall`, not a kernel proof. -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall

-- `Task.compileWatReturnCall`.
#guard (Pipeline.compileWat {} .plain returnCallSrc.toUTF8).toOption == some returnCallWat

end Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall.Tests
