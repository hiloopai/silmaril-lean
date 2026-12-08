module

public import Silmaril.Formats.Compression.Lossless.Analysis.Count.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Count

/-! Finite counting for lossless codes. Mathlib-free.

Lawfulness forces the encodings chosen for distinct plaintexts to be distinct
stored byte strings. So a duplicate-free list of plaintexts that each have an
encoding of length at most `m` has at most `Σ_{k ≤ m} 256 ^ k` members. In
particular, no lawful code encodes every byte string of length `n` strictly
shorter. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u v

/-- Every byte value is listed. -/
theorem mem_allBytes (b : UInt8) : b ∈ allBytes := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.mem_allBytes

/-- `bytesOfLength k` lists exactly the strings of length `k`. -/
theorem mem_bytesOfLength (k : Nat) (l : Bytes) : l ∈ bytesOfLength k ↔ l.length = k := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.mem_bytesOfLength

/-- There are `256 ^ k` of them. -/
theorem length_bytesOfLength (k : Nat) : (bytesOfLength k).length = 256 ^ k := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.length_bytesOfLength

/-- Without repetition. -/
theorem nodup_bytesOfLength (k : Nat) : (bytesOfLength k).Nodup := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.nodup_bytesOfLength

/-- `bytesUpTo m` lists exactly the strings of length at most `m`. -/
theorem mem_bytesUpTo (m : Nat) (l : Bytes) : l ∈ bytesUpTo m ↔ l.length ≤ m := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.mem_bytesUpTo

/-- There are `countUpTo m` of them. -/
theorem length_bytesUpTo (m : Nat) : (bytesUpTo m).length = countUpTo m := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.length_bytesUpTo

/-- `Σ_{k ≤ m} 256 ^ k < 256 ^ (m + 1)`. -/
theorem countUpTo_lt (m : Nat) : countUpTo m < 256 ^ (m + 1) := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Count.countUpTo_lt

/-- Pigeonhole: if no witness serves two elements, distinct elements need distinct witnesses. -/
theorem length_le_of_witness {α : Type u} {β : Type v} [DecidableEq β] {R : β → α → Prop}
    (unique : ∀ {s : β} {x y : α}, R s x → R s y → x = y) {S : List α} {T : List β}
    (nodup : S.Nodup) (cover : ∀ x ∈ S, ∃ s ∈ T, R s x) : S.length ≤ T.length :=
  Proofs.Formats.Compression.Lossless.Analysis.Count.length_le_of_witness (R := R) unique nodup cover

/-- Distinct plaintexts of a lawful code have distinct stored forms. -/
theorem stored_ne {α : Type u} {R : Rel α} (lawful : R.Lawful) {s t : Bytes} {x y : α}
    (hx : R s x) (hy : R t y) (ne : x ≠ y) : s ≠ t :=
  Proofs.Formats.Compression.Lossless.Analysis.Count.stored_ne (R := R) lawful hx hy ne

/-- A choice of encoding for a lawful code is injective. -/
theorem choice_injective {α : Type u} {R : Rel α} (lawful : R.Lawful) {enc : α → Bytes}
    (valid : ∀ x, R (enc x) x) {x y : α} (same : enc x = enc y) : x = y :=
  Proofs.Formats.Compression.Lossless.Analysis.Count.choice_injective (R := R) lawful valid same

/-- Plaintexts that each have an encoding of length at most `m` number at most `Σ_{k ≤ m} 256 ^ k`. -/
theorem length_le_countUpTo {α : Type u} {R : Rel α} (lawful : R.Lawful) {S : List α} (nodup : S.Nodup)
    {m : Nat} (cover : ∀ x ∈ S, ∃ s, R s x ∧ s.length ≤ m) : S.length ≤ countUpTo m :=
  Proofs.Formats.Compression.Lossless.Analysis.Count.length_le_countUpTo (R := R) lawful nodup cover

/-- No lawful code encodes every byte string of length `n` strictly shorter. -/
theorem no_universal_shortening (n : Nat) {R : Rel Bytes} (lawful : R.Lawful) :
    ¬ ∀ x : Bytes, x.length = n → ∃ s, R s x ∧ s.length < n :=
  Proofs.Formats.Compression.Lossless.Analysis.Count.no_universal_shortening (R := R) n lawful

end Silmaril.Formats.Compression.Lossless.Analysis
