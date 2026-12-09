module

import Silmaril.Wasm.Wax.Full.CoreWat.Call.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Call.Defs

/-! # Executable evidence for the call-and-global `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatCall`, not a kernel proof. The kernel boundary is the one of the
i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Call.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.Call

-- `Task.compileWatCall`.
#guard (Pipeline.compileWat {} .plain callSrc.toUTF8).toOption == some callWat

end Silmaril.Wasm.Wax.Full.CoreWat.Call.Tests
