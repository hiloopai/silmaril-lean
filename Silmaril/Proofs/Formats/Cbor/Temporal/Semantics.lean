module

public import Silmaril.Formats.Cbor.Temporal.Defs

public section

namespace Silmaril.Proofs.Formats.Cbor.Temporal

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Temporal
open Silmaril.Numeric.Ieee754

theorem parseEpoch_float {width bits w t : Nat} {bias : Int}
    (format : floatParameters width = some (w, t, bias)) (fits : bits < 256 ^ width) :
    parseEpoch (.float width bits) =
      let d := Silmaril.Numeric.Ieee754.decode w t bits
      if d.exponent = maxExponentField w then .error .nonFinite
      else if d.exponent = 0 then
        .ok ⟨signed d.sign ((d.trailingSignificand / (2 ^ t : Nat) : Rat) *
          (2 : Rat) ^ (1 - bias))⟩
      else
        .ok ⟨signed d.sign ((1 + d.trailingSignificand / (2 ^ t : Nat) : Rat) *
          (2 : Rat) ^ ((d.exponent : Int) - bias))⟩ := by
  by_cases hExp : (Silmaril.Numeric.Ieee754.decode w t bits).exponent = maxExponentField w
  · simp [parseEpoch, format, fits, finiteValue, hExp]
  · by_cases hZero : (Silmaril.Numeric.Ieee754.decode w t bits).exponent = 0
    · have hMax : 0 ≠ maxExponentField w := by simpa [hZero] using hExp
      simp [parseEpoch, format, fits, finiteValue, hZero, hMax]
    · simp [parseEpoch, format, fits, finiteValue, hExp, hZero]

theorem exactNanoseconds?_iff (epoch : EpochSeconds) (n : Int) :
    epoch.exactNanoseconds? = some n ↔ (n : Rat) = epoch.seconds * 1000000000 := by
  change (if (epoch.seconds * 1000000000).den = 1 then
    some (epoch.seconds * 1000000000).num else none) = some n ↔ _
  generalize epoch.seconds * 1000000000 = scaled
  constructor
  · split
    · intro h
      rw [← Option.some.inj h]
      exact Rat.intCast_num_of_den_eq_one (by assumption)
    · simp
  · intro h
    rw [← h]
    simp

theorem interpret_tag0_text_ok_iff {α ε : Type} (parse : DateTimeParser α ε)
    (bytes : List UInt8) (result : DateTimeText α) :
    interpret parse (.tag 0 (.text bytes)) = .ok (.text result) ↔
      String.fromUTF8? bytes.toByteArray = some result.spelling ∧
      dateTimeSpellingOk result.spelling = true ∧ parse result.spelling = .ok result.parsed := by
  cases result with
  | mk spelling parsed =>
    cases hUtf8 : String.fromUTF8? bytes.toByteArray with
    | none => simp [interpret, hUtf8]
    | some text =>
      cases hSpelling : dateTimeSpellingOk text <;>
        cases hParse : parse text <;>
        simp_all [interpret, Except.mapError]
      all_goals
        intro h
        subst spelling
        simp_all

end Silmaril.Proofs.Formats.Cbor.Temporal
