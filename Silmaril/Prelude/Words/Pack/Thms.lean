module

public import Silmaril.Prelude.Words.Pack.Defs
import Silmaril.Proofs.Prelude.Words.Pack.Basic

/-! # Packed word sequences: theorems

Correctness properties of `KPackedWords`, the packed backend for word sequences.

## Summary of guarantees
- `Words.Pack.chunkGet_val_eq`: chunk word extraction is a bit-shift + mask.
- `Words.Pack.chunkToWordList_length`: `chunkToWordList` returns `cs` words.
- `Words.Pack.toFinList_length`: `toFinList` returns exactly `size` values.
- `Words.Pack.toRefKWord64_size`: the reference view preserves `size`.
- `Words.Pack.toRefKWord64_get?`: the reference view preserves individual words.
- `Words.Pack.fin64_uint64_roundtrip` / `uint64_fin64_roundtrip`: bijections.

## Open task (stacked branch)
`Task.kword64PackedPair_correctness` captures the full per-word correctness for
the two-UInt64-per-chunk case.  The concrete `decide +kernel` examples in
`Pack/Tests.lean` exercise it at specific values.
-/

@[expose] public section

namespace Silmaril.Words.Pack

open Silmaril.Proofs.Prelude.Words.Pack

/-- Chunk word extraction: bit-shift and mask. -/
theorem Words.Pack.chunkGet_val_eq (bw cs : Nat)
    (chunk : Fin (2 ^ (bw * cs))) (i : Nat) :
    (chunkGet bw cs chunk i).val = (chunk.val >>> (i * bw)) % 2 ^ bw :=
  Silmaril.Proofs.Prelude.Words.Pack.chunkGet_val_eq bw cs chunk i

/-- `chunkToWordList` has exactly `cs` elements. -/
theorem Words.Pack.chunkToWordList_length (bw cs : Nat)
    (chunk : Fin (2 ^ (bw * cs))) :
    (chunkToWordList bw cs chunk).length = cs :=
  Silmaril.Proofs.Prelude.Words.Pack.chunkToWordList_length bw cs chunk

/-- `toFinList` has exactly `size` elements. -/
theorem Words.Pack.toFinList_length (pw : KPackedWords bw cs) :
    pw.toFinList.length = pw.size :=
  Silmaril.Proofs.Prelude.Words.Pack.toFinList_length pw

/-- `toFinList[i]? = some (pw.get i)` for `i < size`. -/
theorem Words.Pack.toFinList_get?_eq (pw : KPackedWords bw cs) (i : Nat)
    (hi : i < pw.size) :
    pw.toFinList[i]? = some (pw.get i) :=
  Silmaril.Proofs.Prelude.Words.Pack.toFinList_get?_eq pw i hi

/-- `fin64ToUInt64` and `uint64ToFin64` are inverses. -/
theorem Words.Pack.fin64_uint64_roundtrip (x : Fin (2 ^ 64)) :
    uint64ToFin64 (fin64ToUInt64 x) = x :=
  Silmaril.Proofs.Prelude.Words.Pack.fin64_uint64_roundtrip x

/-- `uint64ToFin64` and `fin64ToUInt64` are inverses. -/
theorem Words.Pack.uint64_fin64_roundtrip (x : UInt64) :
    fin64ToUInt64 (uint64ToFin64 x) = x :=
  Silmaril.Proofs.Prelude.Words.Pack.uint64_fin64_roundtrip x

/-- The reference conversion preserves `size`. -/
theorem Words.Pack.toRefKWord64_size (pw : KWord64Packed) :
    (toRefKWord64 pw).size = pw.size :=
  Silmaril.Proofs.Prelude.Words.Pack.toRefKWord64_size pw

/-- The reference conversion preserves individual word values. -/
theorem Words.Pack.toRefKWord64_get? (pw : KWord64Packed) (i : Nat)
    (hi : i < pw.size) :
    (toRefKWord64 pw).get? i = some (fin64ToUInt64 (pw.get i)) :=
  Silmaril.Proofs.Prelude.Words.Pack.toRefKWord64_get? pw i hi

end Silmaril.Words.Pack
