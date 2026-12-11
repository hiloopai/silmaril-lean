module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Thms
import Silmaril.Wasm.Verify.Kernel.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Tests

open Silmaril.Wasm.Wax.Full OneFuncWriter
open Silmaril.Wasm.Binary.Core.Decode (decodeModule)

private def nested : STree :=
  .ite (.blk (.local 1)) (.bin .rotr (.local 0) (.local 1)) (.local 0)

private theorem compile_nested :
    Pipeline.compile {} (stModuleText nested).toUTF8 = .ok (wasm nested) :=
  compile_rendered (fits_of_len (by decide))

-- Same code, no name section. This rules out *every* source in the family,
-- not just recompilation of this particular tree.
private def bare : ByteArray :=
  ⟨(headBytes ++ [0x0a, 20, 1, 18, 0,
    0x02, 0x7f, 0x20, 1, 0x0b, 0x04, 0x7f, 0x20, 0, 0x20, 1, 0x78,
    0x05, 0x20, 0, 0x0b, 0x0b]).toArray⟩

private theorem bare_not_in_image :
    decodeModule bare = .ok (treeMod .i32 (stCode nested)) ∧
      ¬ ∃ src e, Source src e ∧ Pipeline.compile {} src = .ok bare := by
  have hd : decodeModule bare = .ok (treeMod .i32 (stCode nested)) := by kernel_rfl
  refine ⟨hd, fun h => ?_⟩
  have hs := congrArg ByteArray.size ((image_of_decode hd).1 h).2
  simp [ByteArray.size, bare, wasm, frameBytes, nameSecBytes, nameMapBytes] at hs
  omega

-- Interpreter regression: shifting all locations preserves the exact output.
#guard (Pipeline.compile {} ("\n" ++ stModuleText nested).toUTF8).toOption == some (wasm nested)

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeImage.Tests
