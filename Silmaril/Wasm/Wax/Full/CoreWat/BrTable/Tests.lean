module

import Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatRender

/-! # Executable evidence for the `br_table` `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatBrTable` and for the concrete canonical text, not a kernel
proof. The kernel boundary is the one of
the i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.BrTable

-- `Task.compileWatBrTable`.
#guard (Pipeline.compileWat {} .plain brSrc.toUTF8).toOption == some brWat

-- The canonical text of `brModule` (the renderer is not evaluated in the kernel).
#guard Binaryen.Toolkit.renderWatDocument? canonTree == some canonText

end Silmaril.Wasm.Wax.Full.CoreWat.BrTable.Tests
