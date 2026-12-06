module

import Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatRender

/-! # Executable evidence for the tables-and-indirect-calls `compileWat` hypothesis

The `#guard`s run in Lean's interpreter at elaboration time: they are **executable evidence** for
the staged hypothesis `Task.compileWatCallIndirect` and for the concrete canonical text, not kernel
proofs. The kernel boundary is the one of the i32 singleton (`CoreWat/Tests.lean`):
`Pipeline.compileWat` reaches `Lower.lowerModule` → `lowerModuleAll`, whose evaluation stops at
`partial def Lower.lowerFields` (`Lower/Module/Defs.lean`). -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect

-- `Task.compileWatCallIndirect`.
#guard (Pipeline.compileWat {} .plain ciSrc.toUTF8).toOption == some ciWat

-- The canonical text of `ciModule` (the renderer is not evaluated in the kernel).
#guard Binaryen.Toolkit.renderWatDocument? canonTree == some canonText

end Silmaril.Wasm.Wax.Full.CoreWat.CallIndirect.Tests
