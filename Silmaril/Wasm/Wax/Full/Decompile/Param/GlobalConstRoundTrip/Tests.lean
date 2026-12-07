module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTrip.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Byte identity versus byte equivalence at `b = 42`

* `canonBytes` is the encoder's 44-byte output for `gConstI32 42` (the #8913/#8919 sample).
* `altBytes` is the same bytes plus an empty custom section `"x"` (`00 02 01 78`). That is a valid
  non-canonical encoding.
* The production decoder reads `altBytes` to `gConstI32 42` (`kernel_rfl`). So the round trip
  applies, and its canonical re-encoding is `canonBytes`, which is not `altBytes`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTripTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def canonBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   1, 5, 1, 0x60, 0, 1, 0x7F,
   3, 2, 1, 0,
   6, 6, 1, 0x7F, 0x00, 0x41, 42, 0x0B,
   7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0x00,
   0x0A, 6, 1, 4, 0x00, 0x23, 0x00, 0x0B]

def altBytes : List UInt8 := canonBytes ++ [0, 2, 1, 120]

theorem canon_encode :
    (Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 42)).toOption = some canonBytes := by
  decide +kernel

theorem alt_decode :
    Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨altBytes.toArray⟩ = .ok (gConstI32 42) := by
  kernel_rfl

/-- The non-canonical input round-trips to the module, but its canonical re-encoding differs
from it: byte equivalence, not byte identity. -/
theorem alt_roundTrip_not_identity :
    Convert.decompileBytes ⟨altBytes.toArray⟩ = .ok (gConstAst 42) ∧
      (Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32 42)).toOption ≠ some altBytes := by
  refine ⟨(gConstI32_decode_roundTrip 42 alt_decode).1, ?_⟩
  rw [canon_encode]
  decide

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstRoundTripTests
