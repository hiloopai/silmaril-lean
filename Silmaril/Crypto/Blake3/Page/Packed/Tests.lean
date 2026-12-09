module

import Silmaril.Crypto.Blake3.Page.Packed.Thms

/-! Kernel-checked examples: the one-number-per-chunk paged hash on the official BLAKE3 test
vectors (input byte `i` is `i % 251`). The sizes cover the empty string, a single partial chunk,
one full chunk (ROOT output), a partial second chunk and non-power-of-two chunk counts. -/

namespace Silmaril.Crypto.Blake3.Page.Packed.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage

def input (n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-- 0 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 0) : PagedBytes Packed8192).blake3HashPacked =
    [175, 19, 73, 185, 245, 249, 161, 166, 160, 64, 77, 234, 54, 220, 201, 73, 155, 203, 37, 201, 173, 193, 18, 183, 204, 154, 147, 202, 228, 31, 50, 98] := by
  decide +kernel

/-- 1 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 1) : PagedBytes Packed8192).blake3HashPacked =
    [45, 58, 222, 223, 241, 27, 97, 241, 76, 136, 110, 53, 175, 160, 54, 115, 109, 205, 135, 167, 77, 39, 181, 193, 81, 2, 37, 208, 245, 146, 226, 19] := by
  decide +kernel

/-- 1024 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 1024) : PagedBytes Packed8192).blake3HashPacked =
    [66, 33, 71, 57, 240, 149, 164, 6, 243, 252, 131, 222, 184, 137, 116, 74, 192, 13, 248, 49, 193, 13, 170, 85, 24, 155, 93, 18, 28, 133, 90, 247] := by
  decide +kernel

/-- 1025 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 1025) : PagedBytes Packed8192).blake3HashPacked =
    [208, 2, 120, 174, 71, 235, 39, 179, 79, 174, 207, 103, 180, 254, 38, 63, 130, 213, 65, 41, 22, 193, 255, 217, 124, 140, 183, 251, 129, 75, 132, 68] := by
  decide +kernel

/-- 3073 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 3073) : PagedBytes Packed8192).blake3HashPacked =
    [113, 36, 180, 149, 1, 1, 47, 129, 204, 127, 17, 202, 6, 158, 201, 34, 108, 236, 184, 162, 200, 80, 207, 230, 68, 227, 39, 210, 45, 62, 28, 211] := by
  decide +kernel

/-- 4097 bytes (official vector). -/
example : (PagedBytes.ofBytes (input 4097) : PagedBytes Packed8192).blake3HashPacked =
    [155, 64, 82, 179, 143, 28, 95, 200, 177, 249, 255, 122, 199, 178, 124, 210, 66, 72, 123, 61, 137, 13, 21, 201, 106, 28, 37, 184, 170, 15, 185, 149] := by
  decide +kernel

/-! Short tails: a 100-byte tail with arbitrary bits above byte 100 hashes like the clean tail,
and differs from hashing the 1024 padded bytes as a full chunk. -/

def tail : Nat := KBytes.leVal (input 100)

example : PackedPage.leafOutput false 3 100 (tail + 2 ^ 800 * 0xDEADBEEF) = PackedPage.leafOutput false 3 100 tail ∧
    PackedPage.leafOutput true 0 100 tail ≠ Chunk1024.compress1024 true 0 tail := by
  decide +kernel

/-- Split each chunk into two sectors (`toSectorChunks`) and hash with the existing path: 1025
bytes (official vector). -/
example : (PagedBytes.ofBytes (input 1025) : PagedBytes Packed8192).toSectorChunks.blake3HashSwar =
    [208, 2, 120, 174, 71, 235, 39, 179, 79, 174, 207, 103, 180, 254, 38, 63, 130, 213, 65, 41, 22, 193, 255, 217, 124, 140, 183, 251, 129, 75, 132, 68] := by
  decide +kernel

end Silmaril.Crypto.Blake3.Page.Packed.Tests
