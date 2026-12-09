module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Counting byte strings

Explicit enumerations of byte strings by length, for finite counting
arguments about lossless codes. Mathlib-free.

- `allBytes`: the 256 byte values;
- `bytesOfLength k`: every byte string of length exactly `k` (`256 ^ k` of them);
- `bytesUpTo m`: every byte string of length at most `m`;
- `countUpTo m = Σ_{k ≤ m} 256 ^ k`, the number of such strings. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

/-- The 256 byte values. -/
def allBytes : List UInt8 := (List.finRange 256).map UInt8.ofFin

/-- Every byte string of length exactly `k`. -/
def bytesOfLength : Nat → List Bytes
  | 0 => [[]]
  | k + 1 => allBytes.flatMap fun b => (bytesOfLength k).map (b :: ·)

/-- Every byte string of length at most `m`. -/
def bytesUpTo (m : Nat) : List Bytes := (List.range (m + 1)).flatMap bytesOfLength

/-- `Σ_{k ≤ m} 256 ^ k`. -/
def countUpTo (m : Nat) : Nat := ((List.range (m + 1)).map (256 ^ ·)).sum

end Silmaril.Formats.Compression.Lossless.Analysis
