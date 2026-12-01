module

public import Silmaril.Prelude.Words.Pack.Defs
import Mathlib.Tactic

/-! Raw proofs backing `Silmaril.Prelude.Words.Pack.Thms`.

All public declarations here are accessed via the Pack Thms header.
-/

public section
namespace Silmaril.Proofs.Prelude.Words.Pack

open Silmaril.Words.Pack

/-! ## Chunk-level correctness -/

/-- `chunkGet` returns a value in `[0, 2^bw)`. (This is enforced by the `Fin`
type, but here we also note that the result is exactly the `i`-th `bw`-bit window.) -/
theorem chunkGet_val_eq (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) (i : Nat) :
    (chunkGet bw cs chunk i).val = (chunk.val >>> (i * bw)) % 2 ^ bw := rfl

/-- `chunkToWordList` has exactly `cs` elements. -/
theorem chunkToWordList_length (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) :
    (chunkToWordList bw cs chunk).length = cs := by
  simp [chunkToWordList, List.length_map, List.length_range]

/-- `chunkGet bw cs chunk i` agrees with `(chunkToWordList bw cs chunk)[i]?`. -/
theorem chunkToWordList_get? (bw cs : Nat) (chunk : Fin (2 ^ (bw * cs))) (i : Nat) :
    (chunkToWordList bw cs chunk)[i]? = if i < cs then some (chunkGet bw cs chunk i) else none := by
  simp only [chunkToWordList, List.getElem?_map, List.getElem?_range]
  split_ifs with hi <;> simp [hi]

/-! ## KPackedWords.get properties -/

/-- `get` returns `⟨0, _⟩` for out-of-bounds indices. -/
theorem get_out_of_bounds (pw : KPackedWords bw cs) (i : Nat) (hi : pw.size ≤ i) :
    pw.get i = ⟨0, Nat.pos_pow_of_pos _ (by norm_num)⟩ := by
  simp [KPackedWords.get, Nat.not_lt.mpr hi]

/-- For `cs = 0`, `get` always returns zero. -/
theorem get_cs_zero (pw : KPackedWords bw 0) (i : Nat) :
    pw.get i = ⟨0, Nat.pos_pow_of_pos _ (by norm_num)⟩ := by
  simp [KPackedWords.get]

/-! ## `toFinList` length -/

/-- `toFinList` has exactly `size` elements. -/
theorem toFinList_length (pw : KPackedWords bw cs) :
    pw.toFinList.length = pw.size := by
  simp [KPackedWords.toFinList, List.length_map, List.length_range]

/-- `toFinList[i]? = some (pw.get i)` for `i < pw.size`. -/
theorem toFinList_get?_eq (pw : KPackedWords bw cs) (i : Nat) (hi : i < pw.size) :
    pw.toFinList[i]? = some (pw.get i) := by
  simp only [KPackedWords.toFinList, List.getElem?_map, List.getElem?_range]
  simp [hi]

/-! ## Reference conversion correctness -/

/-- `fin64ToUInt64` and `uint64ToFin64` are inverses. -/
theorem fin64_uint64_roundtrip (x : Fin (2 ^ 64)) :
    uint64ToFin64 (fin64ToUInt64 x) = x := by
  simp [fin64ToUInt64, uint64ToFin64, UInt64.ofNat_toNat]
  exact Fin.ext (UInt64.toNat_ofNat x.val |>.trans (Nat.mod_eq_of_lt x.isLt))

/-- `uint64ToFin64` and `fin64ToUInt64` are inverses. -/
theorem uint64_fin64_roundtrip (x : UInt64) :
    fin64ToUInt64 (uint64ToFin64 x) = x := by
  simp [fin64ToUInt64, uint64ToFin64]
  exact UInt64.ofNat_toNat

/-- `toRefKWord64` has the same size as the input. -/
theorem toRefKWord64_size (pw : KWord64Packed) :
    (toRefKWord64 pw).size = pw.size := by
  simp [toRefKWord64, KTokens.size_eq, KPackedWords.toFinList, List.length_map, List.length_range]

/-- The reference view preserves word values:
`(toRefKWord64 pw).get? i = some (fin64ToUInt64 (pw.get i))` for `i < pw.size`. -/
theorem toRefKWord64_get? (pw : KWord64Packed) (i : Nat) (hi : i < pw.size) :
    (toRefKWord64 pw).get? i = some (fin64ToUInt64 (pw.get i)) := by
  simp only [toRefKWord64, KTokens.get?_eq, KTokens.toList_ofList]
  rw [List.getElem?_map, toFinList_get?_eq pw i hi]
  simp

/-! ## kword64PackedPair correctness

The full per-word correctness of `kword64PackedPair` requires bit-shift arithmetic
(`(a + b * 2^64) / 2^64 = b` when `a < 2^64`).  The concrete examples in
`Pack/Tests.lean` exercise this via `decide +kernel`.  The general theorem is
stated here as a `Task` pending a bit-arithmetic lemma for the stacked branch. -/

/-- Open task: prove `kword64PackedPair a b |>.get i = uint64ToFin64 (if i = 0 then a else b)`
for the genuine multiword (128-bit, 2×UInt64) chunk.  Requires the lemma:
`∀ a b : Nat, a < 2^64 → (a + b * 2^64) / 2^64 = b`. -/
def Task.kword64PackedPair_correctness : Prop :=
  ∀ (a b : UInt64) (i : Fin 2),
    (kword64PackedPair a b).get i.val = uint64ToFin64 (if i.val = 0 then a else b)

end Silmaril.Proofs.Prelude.Words.Pack
