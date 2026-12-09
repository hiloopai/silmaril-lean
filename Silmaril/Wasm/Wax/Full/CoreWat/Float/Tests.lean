module

import Silmaril.Wasm.Wax.Full.CoreWat.Float.Thms
meta import Silmaril.Wasm.Wax.Full.CoreWat.Float.Defs

/-! # Executable evidence for the float `compileWat` hypothesis

The `#guard` runs in Lean's interpreter at elaboration time: it is **executable evidence** for the
staged hypothesis `Task.compileWatFloat`, not a kernel proof. The kernel boundary is the one of the
i32 singleton (`CoreWat/Tests.lean`): `Pipeline.compileWat` reaches `Lower.lowerModule` →
`lowerModuleAll`, whose evaluation stops at `partial def Lower.lowerFields`
(`Lower/Module/Defs.lean`). Making `fieldInstrs` and `fieldTypeRefs` total (#8417) does not change
that; `flattenGuarded` is also still `partial`. -/

namespace Silmaril.Wasm.Wax.Full.CoreWat.Float.Tests

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.CoreWat.Float

-- `Task.compileWatFloat`.
#guard (Pipeline.compileWat {} .plain floatSrc.toUTF8).toOption == some floatWat

end Silmaril.Wasm.Wax.Full.CoreWat.Float.Tests
