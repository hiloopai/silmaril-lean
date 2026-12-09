module

public import Silmaril.Languages.Starlark.Lists.PercentFormat.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions.Builtins (FormatPiece)

private theorem integer_eq {number out} (ran : PercentCharacterInts number out) :
    percentCharacterInt number = out := by
  cases ran with
  | scalar lower upper valid =>
    have nonSurrogate : ¬ (0xD800 ≤ number ∧ number ≤ 0xDFFF) := by omega
    simp [percentCharacterInt, lower, upper, nonSurrogate]
  | surrogate lower upper =>
    have nonnegative : 0 ≤ number := by omega
    have bound : number ≤ 0x10FFFF := by omega
    simp [percentCharacterInt, nonnegative, bound, lower, upper]
  | outOfRange invalid =>
    have outOfRange : ¬ (0 ≤ number ∧ number ≤ 0x10FFFF) := by omega
    simp [percentCharacterInt, outOfRange]

private theorem integer_total (number : Int) : ∃ out, PercentCharacterInts number out := by
  by_cases range : 0 ≤ number ∧ number ≤ 0x10FFFF
  · by_cases surrogate : 0xD800 ≤ number ∧ number ≤ 0xDFFF
    · exact ⟨_, .surrogate surrogate.1 surrogate.2⟩
    · exact ⟨_, .scalar range.1 range.2 (by omega)⟩
  · exact ⟨_, .outOfRange (by omega)⟩

private theorem size_of_prefix {bytes tail : ByteArray} {c : Char}
    (encoded : bytes = (String.utf8EncodeChar c).toByteArray ++ tail) :
    bytes.size = c.utf8Size + tail.size := by
  rw [encoded]
  simp

private theorem decode_of_prefix {bytes tail : ByteArray} {c : Char}
    (encoded : bytes = (String.utf8EncodeChar c).toByteArray ++ tail) :
    bytes.utf8DecodeChar? 0 = some c :=
  encoded ▸ ByteArray.utf8DecodeChar?_utf8EncodeChar_append

private theorem decode_none_of_no_prefix {bytes : ByteArray}
    (absent : ∀ c tail, bytes ≠ (String.utf8EncodeChar c).toByteArray ++ tail) :
    bytes.utf8DecodeChar? 0 = none := by
  cases decoded : bytes.utf8DecodeChar? 0 with
  | none => rfl
  | some c =>
    obtain ⟨tail, encoded⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some decoded
    exact (absent c tail encoded).elim

private theorem characterBytes_eq {bytes out} (ran : PercentCharacterStrings bytes out) :
    percentCharacterBytes bytes = out := by
  cases ran with
  | scalar encoded empty =>
    simp [percentCharacterBytes, decode_of_prefix encoded, size_of_prefix encoded, empty]
  | @extra c tail encoded nonempty =>
    have different : c.utf8Size ≠ bytes.size := by have := size_of_prefix encoded; omega
    simp [percentCharacterBytes, decode_of_prefix encoded, different]
  | malformed noPrefix one =>
    simp [percentCharacterBytes, decode_none_of_no_prefix noPrefix, one]
  | malformedWidth noPrefix other =>
    simp [percentCharacterBytes, decode_none_of_no_prefix noPrefix, other]

private theorem characterBytes_total (bytes : ByteArray) : ∃ out, PercentCharacterStrings bytes out := by
  cases decoded : bytes.utf8DecodeChar? 0 with
  | some c =>
    obtain ⟨tail, encoded⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some decoded
    by_cases empty : tail.size = 0
    · exact ⟨_, .scalar encoded empty⟩
    · exact ⟨_, .extra encoded (by omega)⟩
  | none =>
    have absent (c : Char) (tail : ByteArray)
        (encoded : bytes = (String.utf8EncodeChar c).toByteArray ++ tail) : False :=
      Option.some_ne_none c ((decode_of_prefix encoded).symm.trans decoded)
    by_cases single : bytes.size = 1
    · exact ⟨_, .malformed absent single⟩
    · exact ⟨_, .malformedWidth absent single⟩

private theorem character_eq {value out} (ran : PercentCharacters value out) : percentCharacter value = out := by
  cases ran with
  | integer rendered => exact integer_eq rendered
  | @string value bytes out read rendered =>
    have computes : percentCharacter value = percentCharacterBytes ⟨bytes⟩ := by
      cases value <;> cases read <;> rfl
    exact computes.trans (characterBytes_eq rendered)
  | type noString noInteger =>
    cases value with
    | string | rawString => cases noString
    | scalar scalar =>
      cases scalar with
      | int => exact (noInteger _ rfl).elim
      | _ => rfl
    | _ => rfl

private theorem character_total (value : Value) : ∃ out, PercentCharacters value out := by
  by_cases integer : ∃ number, value = .scalar (.int number)
  · obtain ⟨number, rfl⟩ := integer
    obtain ⟨_, ran⟩ := integer_total number
    exact ⟨_, .integer ran⟩
  · cases read : value.stringBytes? with
    | none => exact ⟨_, .type read (fun number heq => integer ⟨number, heq⟩)⟩
    | some bytes =>
      obtain ⟨_, ran⟩ := characterBytes_total ⟨bytes⟩
      exact ⟨_, .string read ran⟩

theorem percentCharacters_iff (value : Value) (out : Except Error FormatPiece) :
    PercentCharacters value out ↔ percentCharacter value = out := by
  constructor
  · exact character_eq
  · intro computed
    obtain ⟨_, ran⟩ := character_total value
    exact ((character_eq ran).symm.trans computed) ▸ ran

private theorem piece_width (c : Char) : (percentCharacterPiece c).size ≤ 4 := by
  simpa [percentCharacterPiece, FormatPiece.size] using c.utf8Size_le_four

theorem percentCharacter_width {value : Value} {piece : FormatPiece}
    (checked : percentCharacter value = .ok piece) : piece.size ≤ 4 := by
  cases (percentCharacters_iff ..).mpr checked with
  | integer ran => cases ran <;> exact piece_width _
  | string _ ran => cases ran <;> exact piece_width _

end Silmaril.Proofs.Languages.Starlark.Lists
