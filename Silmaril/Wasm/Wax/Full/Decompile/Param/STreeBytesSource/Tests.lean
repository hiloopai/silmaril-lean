module

import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Tests

open Silmaril.Wasm.Wax.Full
open OneFuncWriter STreeWriter

private def nested : STree :=
  .ite (.blk (.local 0)) (.bin .rotl (.local 0) (.local 1)) (.local 1)

private theorem writer_nested :
    let b : ByteArray := ⟨(frameBytes (stBodyBytes nested)).toArray⟩
    Binary.outputBytes (stOut nested) = .ok b ∧ Readback nested b :=
  stOut_readback (by decide)

-- Same module, without the writer's name section and with a padded code-section size (20).
private def padded : ByteArray :=
  ⟨(headBytes ++ [0x0a, 0x94, 0x00, 1, 18, 0,
    0x02, 0x7f, 0x20, 0, 0x0b, 0x04, 0x7f, 0x20, 0, 0x20, 1, 0x77,
    0x05, 0x20, 1, 0x0b, 0x0b]).toArray⟩

private theorem readback_padded : Readback nested padded :=
  readback_of_decode (by kernel_rfl)

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource.Tests
