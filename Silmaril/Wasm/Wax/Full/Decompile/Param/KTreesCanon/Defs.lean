module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # A non-canonical encoding of the `KTree` sample

`ktreesSamplePaddedBytes` is the encoder's `ktreesSampleBytes` followed by a custom section
(`0x00`, size `2`, the one-byte name `"x"` and no payload). The production decoder accepts it as
the same module, but its bytes are not the encoder's. This is the witness that byte
canonicalization of `KTree` modules is not raw input equality.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The sample's encoder bytes, then a trailing custom section named `"x"`. -/
def ktreesSamplePaddedBytes : List UInt8 := ktreesSampleBytes ++ [0, 2, 1, 120]

end Silmaril.Wasm.Wax.Full.Decompile.Param
