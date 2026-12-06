module

import Silmaril.Wasm.Wax.Full.CoreWat.Loop.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Loop.Defs

/-! # Executable evidence for the loop-and-branch `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatLoop`, not a kernel proof. The kernel boundary is the one of the
i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Loop.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.Loop

-- `Task.compileWatLoop`.
#guard (Pipeline.compileWat {} .plain loopSrc.toUTF8).toOption == some loopWat

end Silmaril.Wasm.Wax.Full.CoreWat.Loop.Tests
