module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringPartition.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch.Count

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

theorem partitionMatch_boundaries {receiver separator : String} {offset : Nat}
    (nonempty : separator ≠ "") (found : ByteOccurrence receiver.toUTF8 separator.toUTF8 offset) :
    (String.Pos.Raw.mk offset).IsValid receiver ∧
      (String.Pos.Raw.mk (offset + separator.toUTF8.size)).IsValid receiver := by
  have positive : 0 < separator.toUTF8.size := by
    exact Nat.pos_of_ne_zero (fun empty => nonempty (String.utf8ByteSize_eq_zero_iff.mp empty))
  have same : receiver.toUTF8.extract offset (offset + separator.toUTF8.size) = separator.toUTF8 :=
    ByteArray.ext_iff.mpr (beq_iff_eq.mp ((byteMatchesAt_iff found.1).mpr found))
  have valid : (receiver.toUTF8.extract offset (offset + separator.toUTF8.size)).IsValidUTF8 := by
    rw [same]
    exact separator.isValidUTF8
  have ordered : String.Pos.Raw.mk offset ≤ String.Pos.Raw.mk (offset + separator.toUTF8.size) := by
    simp [String.Pos.Raw.le_iff]
  have within : String.Pos.Raw.mk (offset + separator.toUTF8.size) ≤ receiver.rawEndPos := by
    simpa [String.Pos.Raw.le_iff] using found.1
  rcases (String.Pos.Raw.isValidUTF8_extract_iff _ _ ordered within).mp valid with equal | boundaries
  · have equalOffsets := congrArg String.Pos.Raw.byteIdx equal
    change offset = offset + separator.toUTF8.size at equalOffsets
    omega
  · exact boundaries

theorem fromUTF8?_of_encoding {text : String} {bytes : ByteArray} (encoded : text.toUTF8 = bytes) :
    String.fromUTF8? bytes = some text := by
  have valid : bytes.IsValidUTF8 := encoded ▸ text.isValidUTF8
  rw [String.fromUTF8?, dite_eq_left valid]
  exact congrArg some (String.toByteArray_inj.mp encoded.symm)

private theorem parts_eq {kind : StringPartition} {receiver : String} {separator : Value}
    {out : Except Error (String × String × String)}
    (ran : StringPartitionParts kind receiver separator out) :
    stringPartitionParts kind receiver separator = out := by
  cases ran with
  | separatorType invalid =>
    cases separator <;> first | exact (invalid _ rfl).elim | rfl
  | empty => rfl
  | hit nonempty found left right =>
    simp only [stringPartitionParts, ite_eq_right nonempty,
      (byteSearches_iff_byteSearch ..).mp found, fromUTF8?_of_encoding left, fromUTF8?_of_encoding right]
    rfl
  | firstMiss tag nonempty absent =>
    subst kind
    simp only [stringPartitionParts, ite_eq_right nonempty, StringPartition.reverse,
      (byteSearches_iff_byteSearch ..).mp absent]
    rfl
  | lastMiss tag nonempty absent =>
    subst kind
    simp only [stringPartitionParts, ite_eq_right nonempty, StringPartition.reverse,
      (byteSearches_iff_byteSearch ..).mp absent]
    rfl

private theorem parts_total (kind : StringPartition) (receiver : String) (separator : Value) :
    ∃ out, StringPartitionParts kind receiver separator out := by
  cases separator with
  | string separator =>
    by_cases empty : separator = ""
    · subst separator
      exact ⟨_, .empty⟩
    · cases searched : byteSearch kind.reverse receiver.toUTF8 separator.toUTF8 with
      | none =>
        cases kind
        · exact ⟨_, .firstMiss rfl empty ((byteSearches_iff_byteSearch ..).mpr searched)⟩
        · exact ⟨_, .lastMiss rfl empty ((byteSearches_iff_byteSearch ..).mpr searched)⟩
      | some offset =>
        have selected := (byteSearches_iff_byteSearch ..).mpr searched
        have occurs : ByteOccurrence receiver.toUTF8 separator.toUTF8 offset := by
          cases selected with
          | hit matched _ => exact matched
        obtain ⟨start, stop⟩ := partitionMatch_boundaries empty occurs
        let left := String.fromUTF8 _ start.isValidUTF8_extract_zero
        let right := String.fromUTF8 _ stop.isValidUTF8_extract_utf8ByteSize
        exact ⟨.ok (left, separator, right), .hit empty selected rfl rfl⟩
  | _ => exact ⟨_, .separatorType (by intro _ eq; cases eq)⟩

theorem stringPartitions_iff_stringPartitionAt (state : State) (kind : StringPartition)
    (receiver : String) (separator : Value) (out : Outcome Value) :
    StringPartitions state kind receiver separator out ↔
      stringPartitionAt kind receiver separator state = out := by
  constructor
  · intro ran
    cases ran with
    | failed parts => rw [stringPartitionAt, parts_eq parts]; rfl
    | allocated parts => rw [stringPartitionAt, parts_eq parts]; rfl
  · intro eq
    rw [← eq, stringPartitionAt]
    obtain ⟨parts, ran⟩ := parts_total kind receiver separator
    rw [parts_eq ran]
    cases parts with
    | error => exact .failed ran
    | ok fields =>
      obtain ⟨left, middle, right⟩ := fields
      exact .allocated ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
