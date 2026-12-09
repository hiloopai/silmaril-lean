module

import Silmaril.Wasm.Wax.Full.CoreWat.Local.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Local.Defs

/-! # Executable evidence for the parameters-and-locals `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatLocal`, not a kernel proof. The kernel boundary is the one of
the i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Local.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.Local

-- `Task.compileWatLocal`.
#guard (Pipeline.compileWat {} .plain localSrc.toUTF8).toOption == some localWat

end Silmaril.Wasm.Wax.Full.CoreWat.Local.Tests
