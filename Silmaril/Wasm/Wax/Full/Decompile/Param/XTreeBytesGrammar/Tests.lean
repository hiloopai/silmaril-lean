module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytesGrammar.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

/-! # A non-canonical encoding of `xtreesModL unaryFns`

`altBytes` is the encoder's 93-byte output for `xtreesModL unaryFns` (as in
`XTreeBytes.Tests`) followed by an empty custom section named `"x"` (`0x00 0x02 0x01 0x78`).
That is a harmless alternate encoding, which the encoder never writes.
* `alt_decode`: the certified decoder reads it to `xtreesModL unaryFns`, by the kernel's
  definitional check (`kernel_rfl`).
* `alt_decompileBytes`: production `decompileBytes` on it gives `xtreesAstL unaryFns`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytesGrammarTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def altBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 17, 3, 96, 2, 127, 127, 1, 127, 96, 1, 126, 1, 126, 96, 1, 127,
   1, 127, 3, 4, 3, 0, 1, 2, 7, 13, 3, 1, 103, 0, 0, 1, 97, 0, 1, 1, 99, 0, 2, 10, 43, 3, 7, 0, 32,
   0, 32, 1, 106, 11, 15, 1, 1, 126, 32, 0, 196, 121, 33, 1, 32, 0, 34, 1, 123, 11, 17, 1, 1, 127,
   32, 0, 34, 1, 65, 3, 16, 0, 104, 33, 1, 32, 1, 11] ++ [0, 2, 1, 120]

theorem alt_decode :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨altBytes.toArray⟩ = .ok (xtreesModL unaryFns) := by
  kernel_rfl

theorem alt_decompileBytes :
    Convert.decompileBytes ⟨altBytes.toArray⟩ = .ok (xtreesAstL unaryFns) :=
  xtreesModL_decompileBytes_of_decode unaryFns (by decide) (by decide) (by decide) (by decide)
    alt_decode

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytesGrammarTests
