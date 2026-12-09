module

import Silmaril.Wasm.Wax.Full.CoreWat.Arith.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Arith.Defs

/-! # Executable evidence for the straight-line arithmetic `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatArith`, not a kernel proof. The kernel boundary is the one of
the i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Arith.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.Arith

-- `Task.compileWatArith`.
#guard (Pipeline.compileWat {} .plain arithSrc.toUTF8).toOption == some arithWat

end Silmaril.Wasm.Wax.Full.CoreWat.Arith.Tests
