module

import Silmaril.Wasm.Wax.Full.Decompile.Param.PwEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.PwEncodeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The representative's write costs `instrBound (x_0 + x_1) + 2 = 7`, its value `2`. -/
example : pwBound pwRepWrites pwRepValue = 9 := by decide

example : pwBound pwRepWrites pwRepValue + 8 < 2 ^ 32 := by decide

/-- The production encoder succeeds on the source-prefix representative. -/
example : ∃ bs, encodeModule? (pwMod .i32 pwRepWrites pwRepValue) = .ok bs :=
  pwMod_encodeModule_ok .i32 pwRepWrites pwRepValue (by decide)

example : ∃ bs, encodeModule? (pwMod .i64 [] pwRepValue) = .ok bs :=
  pwMod_encodeModule_ok_nil .i64 pwRepValue (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.PwEncodeTests
