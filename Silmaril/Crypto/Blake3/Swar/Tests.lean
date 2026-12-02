module

import Silmaril.Crypto.Blake3.Swar.Thms

/-! Kernel-checked examples for the SWAR backend (`decide +kernel`). Byte `i` of `input n` is
`i % 251`, the pattern of the official BLAKE3 test vectors; the 8192-byte digest is from `b3sum`
1.8.9. Each example takes the kernel well under a second except the 8192-byte hash (≈ 4 s, of
which ≈ 0.7 s builds the input list). -/

namespace Silmaril.Crypto.Blake3.Swar.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-- The empty input is one ROOT compression of an empty block (flags `1 | 2 | 8`): its output is
the official empty-input digest, little-endian. -/
example : compressO256 (CV.toO256 iv) 0#512 0 0 11 =
    0x62321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af#256 := by
  decide +kernel

/-- The drop-in backend agrees with `compress32` on an input with every field non-trivial. -/
example : compressSwar ⟨#v[1, 2, 3, 4, 5, 6, 7, 8], #v[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    21, 22, 23, 24], 0x0123456789ABCDEF, 0xFFFFFFFF, 0x80000001⟩ =
    compress32 ⟨#v[1, 2, 3, 4, 5, 6, 7, 8], #v[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      23, 24], 0x0123456789ABCDEF, 0xFFFFFFFF, 0x80000001⟩ := by
  decide +kernel

/-- A one-chunk input from a `KBytes`-style leaf: the root chunk output is the digest. -/
example : digestBytes (cvOfNat (chunkOutputNat true 0 0 0)) =
    [0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
     0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62] := by
  decide +kernel

example : hashSwar (input 2049) =
    [0x5f, 0x4d, 0x72, 0xf4, 0x0d, 0x7a, 0x5f, 0x82, 0xb1, 0x5c, 0xa2, 0xb2, 0xe4, 0x4b, 0x1d, 0xe3,
     0xc2, 0xef, 0x86, 0xc4, 0x26, 0xc9, 0x5c, 0x1a, 0xf0, 0xb6, 0x87, 0x95, 0x22, 0x56, 0x30, 0x30] := by
  decide +kernel

/-- Eight chunks (135 compressions). -/
example : hashSwar (input 8192) =
    [0xaa, 0xe7, 0x92, 0x48, 0x4c, 0x8e, 0xfe, 0x4f, 0x19, 0xe2, 0xca, 0x7d, 0x37, 0x1d, 0x8c, 0x46,
     0x7f, 0xfb, 0x10, 0x74, 0x8d, 0x8a, 0x5a, 0x1a, 0xe5, 0x79, 0x94, 0x8f, 0x71, 0x8a, 0x2a, 0x63] := by
  decide +kernel

/-- The relational specification, by `hash_hashSwar` rather than evaluation. -/
example : hash? (some ∘ compress32) (input 8192) = some (hashSwar (input 8192)) :=
  hash_hashSwar _ (by simp [input, validSize])

end Silmaril.Crypto.Blake3.Swar.Tests
