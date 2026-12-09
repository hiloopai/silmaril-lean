module

import Silmaril.Crypto.Blake3.Chunk1024.Thms

/-! Kernel-checked examples for `compress1024` (`decide +kernel`). Byte `i` of `pattern` is
`i % 251`, the official BLAKE3 test pattern. -/

namespace Silmaril.Crypto.Blake3.Chunk1024.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024

def pattern : Nat := KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat (i % 251))

/-- Singleton ROOT: the official 1024-byte digest `42214739f095a406…`, read little-endian. -/
example : compress1024 true 0 pattern =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

/-- Chunk chaining value, counter 5 (Python reference). -/
example : compress1024 false 5 pattern =
    84714615463617020365847264930757355637450588826405990524971109122228579958839 := by
  decide +kernel

/-- A counter above `2^32` (both counter words in use), against the library path. -/
example : compress1024 false (2 ^ 40 + 7) pattern = Swar.chunkOutputNat false (2 ^ 40 + 7) 1024 pattern := by
  decide +kernel

/-- The ROOT output differs from the chaining value of the same chunk. -/
example : compress1024 true 0 pattern ≠ compress1024 false 0 pattern := by decide +kernel

end Silmaril.Crypto.Blake3.Chunk1024.Tests

namespace Silmaril.Crypto.Blake3.Chunk1024.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024

set_option exponentiation.threshold 8192

/-- The pattern chunk as a page (two sectors, stream order). -/
def patternPage : Blake3Page := Blake3Page.ofNatWrap pattern

/-- The pattern chunk as 32 words, stream order. -/
def patternWords : Vector O256 32 :=
  ⟨((List.range 32).map fun k => BitVec.ofNat 256 (pattern >>> (256 * k))).toArray, by simp⟩

/-- Every representation gives the official singleton digest. -/
example : compress1024Page true 0 patternPage =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

example : compress1024Words true 0 patternWords =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

/-- And the same chaining value with a counter above `2^32`. -/
example : compress1024Words false (2 ^ 40 + 7) patternWords = compress1024Page false (2 ^ 40 + 7) patternPage := by
  decide +kernel

end Silmaril.Crypto.Blake3.Chunk1024.Tests

namespace Silmaril.Crypto.Blake3.Chunk1024.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Chunk1024

/-- The pattern chunk as sixteen cache lines, stream order. -/
def patternLines : Vector CacheLine 16 :=
  ⟨((List.range 16).map fun t => CacheLine.ofNatWrap (pattern >>> (512 * t))).toArray, by simp⟩

/-- The official singleton digest through the cache lines. -/
example : compress1024Lines true 0 patternLines =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

/-- Lines, page and words agree on a chaining value with a counter above `2^32`. -/
example : compress1024Lines false (2 ^ 40 + 7) patternLines = compress1024Page false (2 ^ 40 + 7) patternPage ∧
    compress1024Lines false (2 ^ 40 + 7) patternLines = compress1024Words false (2 ^ 40 + 7) patternWords := by
  decide +kernel

/-! One `Packed8192`: direct shifts, and split into two sectors with `Packed8192.toSectors`. -/

def patternPacked : Packed8192 := PackedNat.ofNatWrap pattern

example : compress1024Packed true 0 patternPacked =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 ∧
    compress1024Split true 0 patternPacked =
    111881208524973610802214738455996712697215643049112372884268304962471508517186 := by
  decide +kernel

/-- Split then concatenate is the identity, and the split sectors are the page's sectors. -/
example : Packed8192.ofSectors patternPacked.toSectors.1 patternPacked.toSectors.2 = patternPacked ∧
    patternPacked.toSectors = (patternPage.first, patternPage.second) := by
  decide +kernel

end Silmaril.Crypto.Blake3.Chunk1024.Tests
