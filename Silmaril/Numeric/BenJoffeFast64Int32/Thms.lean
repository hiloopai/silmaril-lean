module

public import Silmaril.Numeric.BenJoffeFast64Int32.Defs
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.BenJoffeFast64Int32.Decode
import Silmaril.Proofs.Numeric.BenJoffeFast64Int32.Encode

/-! # Exact coverage of Article 3's Int32 benchmark header -/

public section

namespace Silmaril.Numeric.BenJoffeFast64Int32

open Gregorian (CivilDate)
open BenJoffeFastDate64 (Profile)

/-- Effective epoch days stay between the exact lower guard and the reverse origin. -/
theorem effectiveDay_bounds (day : BitVec 32) :
    minExactDay ≤ effectiveDay day ∧ effectiveDay day ≤ dayShift :=
  Proofs.Numeric.BenJoffeFast64Int32.effectiveDay_bounds day

/-- The UInt32 reverse count, interpreted as an unsigned integer. -/
theorem reverseWord_eq (day : BitVec 32) :
    (reverseWord day).toNat = (dayShift - effectiveDay day).toNat :=
  Proofs.Numeric.BenJoffeFast64Int32.reverseWord_eq day

/-- Both profiles decode to the Gregorian date of the effective epoch day. -/
theorem decodeWord_effective (profile : Profile) (day : BitVec 32) :
    decodeWord profile day = CivilDate.ofEpochDay (effectiveDay day) :=
  Proofs.Numeric.BenJoffeFast64Int32.decodeWord_effective profile day

/-- The decoder is exact on the inclusive interval [-2147476476, 2147483647]. -/
theorem decodeWord_eq (profile : Profile) (day : BitVec 32) (guard : minExactDay ≤ day.toInt) :
    decodeWord profile day = CivilDate.ofEpochDay day.toInt := by
  rw [decodeWord_effective, effectiveDay]
  simp [Int.not_lt.mpr guard]

/-- Every input in [-2147483648, -2147476477] decodes 2^32 days ahead. -/
theorem decodeWord_eq_wrap (profile : Profile) (day : BitVec 32) (wrap : day.toInt < minExactDay) :
    decodeWord profile day = CivilDate.ofEpochDay (day.toInt + 4294967296) := by
  simp [decodeWord_effective, effectiveDay, wrap]

/-- The produced date is valid across the entire signed Int32 input range. -/
theorem decodeWord_valid (profile : Profile) (day : BitVec 32) :
    (decodeWord profile day).Valid := by
  rw [decodeWord_effective]
  exact CivilDate.ofEpochDay_valid _

/-- Gregorian readback succeeds and returns the effective epoch day. -/
theorem decodeWord_toEpochDay (profile : Profile) (day : BitVec 32) :
    (decodeWord profile day).toEpochDay? = some (effectiveDay day) := by
  rw [decodeWord_effective, CivilDate.toEpochDay?_ofEpochDay]

/-- The signed Gregorian readback error is exactly zero or positive 2^32. -/
theorem observedError_eq (profile : Profile) (day : BitVec 32) :
    observedError profile day = some (if day.toInt < minExactDay then 4294967296 else 0) := by
  simp [observedError, decodeWord_toEpochDay, effectiveDay]
  omega

/-- Agreement with the wide source on the same signed input holds exactly on
the narrow source's exact interval. -/
theorem decodeWord_eq_wide_iff (profile : Profile) (day : BitVec 32) :
    decodeWord profile day = BenJoffeFastDate64.decodeWord profile (day.signExtend 64) ↔
      minExactDay ≤ day.toInt :=
  Proofs.Numeric.BenJoffeFast64Int32.decodeWord_eq_wide_iff profile day

/-- A valid date with a signed Int32 epoch day satisfies the inverse's
signed-year and biased March-year bounds. -/
theorem encode_guard_of_signedDay {date : CivilDate} {day : Int}
    (epoch : date.toEpochDay? = some day) (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) :
    EncodeYearInRange date :=
  Proofs.Numeric.BenJoffeFast64Int32.encode_guard_of_signedDay epoch lo hi

/-- Under the year bias guard and Gregorian validity, the inverse returns
the low 32 bits of the exact epoch day. -/
theorem encodeWord_mod {date : CivilDate} {day : Int}
    (epoch : date.toEpochDay? = some day) (guard : EncodeYearInRange date) :
    encodeWord date = BitVec.ofInt 32 day :=
  Proofs.Numeric.BenJoffeFast64Int32.encodeWord_mod epoch guard

/-- The signed return value is exact for every valid date with an Int32 epoch day. -/
theorem encodeWord_eq {date : CivilDate} {day : Int} (epoch : date.toEpochDay? = some day)
    (lo : -2147483648 ≤ day) (hi : day ≤ 2147483647) : (encodeWord date).toInt = day := by
  rw [encodeWord_mod epoch (encode_guard_of_signedDay epoch lo hi)]
  exact BitVec.toInt_ofInt_eq_self (by decide) lo (by omega)

/-- The inverse recovers the input bits even when the decoded civil date
is ahead by 2^32 days. -/
theorem encodeWord_decodeWord (profile : Profile) (day : BitVec 32) :
    encodeWord (decodeWord profile day) = day :=
  Proofs.Numeric.BenJoffeFast64Int32.encodeWord_decodeWord profile day

end Silmaril.Numeric.BenJoffeFast64Int32
