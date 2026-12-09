module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

theorem byteMatchesAt_iff {window needle : ByteArray} {offset : Nat}
    (fits : offset + needle.size ≤ window.size) :
    byteMatchesAt window needle offset = true ↔ ByteOccurrence window needle offset := by
  rw [byteMatchesAt, beq_iff_eq, ByteOccurrence, and_iff_right fits, List.prefix_iff_eq_take,
    ← Array.toList_inj, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]
  exact ⟨Eq.symm, Eq.symm⟩

private theorem matches_eq {window needle : ByteArray} (nonempty : 0 < needle.size)
    {offset count : Nat} (ran : NonemptyByteCounts window needle offset count) (total : Nat) :
    countByteMatches window needle nonempty offset total = total + count := by
  induction ran generalizing total with
  | done past =>
    rw [countByteMatches, ite_eq_right (Nat.not_le.mpr past), Nat.add_zero]
  | skipped fits absent _ ih =>
    have misses : byteMatchesAt window needle _ ≠ true := fun h => absent ((byteMatchesAt_iff fits).mp h)
    rw [countByteMatches, ite_eq_left fits, ite_eq_right misses, ih]
  | matched occurs _ ih =>
    rw [countByteMatches, ite_eq_left occurs.1, ite_eq_left ((byteMatchesAt_iff occurs.1).mpr occurs), ih]
    omega

private theorem matches_total (window needle : ByteArray) (nonempty : 0 < needle.size) (offset : Nat) :
    ∃ count, NonemptyByteCounts window needle offset count := by
  by_cases fits : offset + needle.size ≤ window.size
  · cases tested : byteMatchesAt window needle offset with
    | true =>
      obtain ⟨count, rest⟩ := matches_total window needle nonempty (offset + needle.size)
      exact ⟨count + 1, .matched ((byteMatchesAt_iff fits).mp tested) rest⟩
    | false =>
      obtain ⟨count, rest⟩ := matches_total window needle nonempty (offset + 1)
      exact ⟨count, .skipped fits (fun occurs => Bool.noConfusion (tested.symm.trans
        ((byteMatchesAt_iff fits).mpr occurs))) rest⟩
  · exact ⟨0, .done (Nat.lt_of_not_ge fits)⟩
termination_by window.size + 1 - offset
decreasing_by all_goals omega

private theorem rune_iff (window : ByteArray) (offset : Nat) (c : Char) :
    window.utf8DecodeChar? offset = some c ↔
      ∃ rest, window.extract offset window.size = (String.utf8EncodeChar c).toByteArray ++ rest := by
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
  exact ⟨ByteArray.exists_of_utf8DecodeChar?_eq_some,
    fun ⟨_, encoded⟩ => encoded ▸ ByteArray.utf8DecodeChar?_utf8EncodeChar_append⟩

private theorem runes_eq {window : ByteArray} {offset count : Nat}
    (ran : UTF8RuneCounts window offset count) (total : Nat) :
    countUTF8Runes window offset total = total + count := by
  induction ran generalizing total with
  | done past =>
    rw [countUTF8Runes, ite_eq_right (Nat.not_lt.mpr past), Nat.add_zero]
  | @scalar offset count c rest encoded _ ih =>
    have decode := (rune_iff window offset c).mpr ⟨rest, encoded⟩
    have fits := ByteArray.le_size_of_utf8DecodeChar?_eq_some decode
    have reached : offset < window.size := by have := c.utf8Size_pos; omega
    rw [countUTF8Runes, ite_eq_left reached, decode]
    change countUTF8Runes window (offset + c.utf8Size) (total + 1) = _
    rw [ih]
    omega
  | @malformed offset count reached invalid _ ih =>
    have decode : window.utf8DecodeChar? offset = none := by
      cases read : window.utf8DecodeChar? offset with
      | none => rfl
      | some c =>
        obtain ⟨rest, encoded⟩ := (rune_iff window offset c).mp read
        exact (invalid c rest encoded).elim
    rw [countUTF8Runes, ite_eq_left reached, decode]
    change countUTF8Runes window (offset + 1) (total + 1) = _
    rw [ih]
    omega

private theorem runes_total (window : ByteArray) (offset : Nat) :
    ∃ count, UTF8RuneCounts window offset count := by
  by_cases reached : offset < window.size
  · cases decode : window.utf8DecodeChar? offset with
    | some c =>
      have positive := c.utf8Size_pos
      obtain ⟨count, rest⟩ := runes_total window (offset + c.utf8Size)
      obtain ⟨_, encoded⟩ := (rune_iff window offset c).mp decode
      exact ⟨count + 1, .scalar encoded rest⟩
    | none =>
      obtain ⟨count, rest⟩ := runes_total window (offset + 1)
      exact ⟨count + 1, .malformed reached (fun c tail encoded =>
        Option.some_ne_none c (((rune_iff window offset c).mpr ⟨tail, encoded⟩).symm.trans decode)) rest⟩
  · exact ⟨0, .done (Nat.le_of_not_gt reached)⟩
termination_by window.size - offset
decreasing_by all_goals omega

private theorem count_eq {window needle : ByteArray} {out : Nat} (ran : ByteCounts window needle out) :
    byteCount window needle = out := by
  cases ran with
  | nonempty positive ran => simp only [byteCount, dite_eq_left positive, matches_eq positive ran, Nat.zero_add]
  | emptyNeedle empty ran =>
    simp only [byteCount, empty, Nat.lt_irrefl, dite_false, runes_eq ran, Nat.zero_add]

theorem byteCounts_iff_byteCount (window needle : ByteArray) (out : Nat) :
    ByteCounts window needle out ↔ byteCount window needle = out := by
  constructor
  · exact count_eq
  · intro eq
    suffices existsCount : ∃ n, ByteCounts window needle n by
      obtain ⟨n, ran⟩ := existsCount
      exact ((count_eq ran).symm.trans eq) ▸ ran
    by_cases positive : 0 < needle.size
    · obtain ⟨n, ran⟩ := matches_total window needle positive 0
      exact ⟨n, .nonempty positive ran⟩
    · obtain ⟨n, ran⟩ := runes_total window 0
      exact ⟨n + 1, .emptyNeedle (Nat.eq_zero_of_not_pos positive) ran⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
