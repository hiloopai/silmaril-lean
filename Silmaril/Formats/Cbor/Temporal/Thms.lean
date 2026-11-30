module

public import Silmaril.Formats.Cbor.Temporal.Defs
import Silmaril.Proofs.Formats.Cbor.Temporal.Semantics

public section

namespace Silmaril.Formats.Cbor.Temporal

open Silmaril.Numeric.Ieee754

/-- A fitting major type 0 argument denotes the corresponding epoch second. -/
theorem parseEpoch_uint {n : Nat} (fits : n < 2 ^ 64) :
    parseEpoch (.uint n) = .ok ⟨(Int.ofNat n : Rat)⟩ := by
  simp only [parseEpoch, ite_eq_left fits]

/-- A fitting major type 1 argument denotes epoch second `-1 - n`. -/
theorem parseEpoch_nint {n : Nat} (fits : n < 2 ^ 64) :
    parseEpoch (.nint n) = .ok ⟨(Int.negSucc n : Rat)⟩ := by
  simp only [parseEpoch, ite_eq_left fits]

/-- A fitting float of any supported width has its exact signed IEEE
subnormal/normal value, or is reported as non-finite. -/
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
          (2 : Rat) ^ ((d.exponent : Int) - bias))⟩ :=
  Proofs.Formats.Cbor.Temporal.parseEpoch_float format fits

/-- Success at the nanosecond boundary is equivalent to exact scaled equality. -/
theorem exactNanoseconds?_iff (epoch : EpochSeconds) (n : Int) :
    epoch.exactNanoseconds? = some n ↔ (n : Rat) = epoch.seconds * 1000000000 :=
  Proofs.Formats.Cbor.Temporal.exactNanoseconds?_iff epoch n

/-- Successful tag 0 interpretation preserves the decoded spelling and the
parser result, subject to the RFC 4287 spelling guard. -/
theorem interpret_tag0_text_ok_iff {α ε : Type} (parse : DateTimeParser α ε)
    (bytes : List UInt8) (result : DateTimeText α) :
    interpret parse (.tag 0 (.text bytes)) = .ok (.text result) ↔
      String.fromUTF8? bytes.toByteArray = some result.spelling ∧
      dateTimeSpellingOk result.spelling = true ∧ parse result.spelling = .ok result.parsed :=
  Proofs.Formats.Cbor.Temporal.interpret_tag0_text_ok_iff parse bytes result

/-- The concrete interpreter preserves both the spelling and the RFC 3339 parse. -/
theorem interpretRFC3339_tag0_text_ok_iff (bytes : List UInt8)
    (result : DateTimeText RFC3339.DateTime) :
    interpretRFC3339 (.tag 0 (.text bytes)) = .ok (.text result) ↔
      String.fromUTF8? bytes.toByteArray = some result.spelling ∧
      dateTimeSpellingOk result.spelling = true ∧
      RFC3339.parseUppercase result.spelling = .ok result.parsed :=
  interpret_tag0_text_ok_iff RFC3339.parseUppercase bytes result

end Silmaril.Formats.Cbor.Temporal
