module

public import Silmaril.Numeric.Gregorian.NeriSchneiderEras.Defs
public import Silmaril.Numeric.Gregorian.DateConversionComparison.Thms
import Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras.Decode

public section

namespace Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.NeriSchneiderEras
open DateConversionComparison DateConversionReferences

theorem decodeWord_exact_iff (day : Int32) :
    decodeWord day = CivilDate.ofEpochDay day.toInt ↔ -dayBias ≤ day.toInt := by
  rw [decodeWord_eq]
  unfold effectiveDay
  split
  · simp_all
  · rename_i lower
    refine ⟨fun h => ?_, fun h => False.elim (lower h)⟩
    have eq := congrArg CivilDate.toEpochDay? h
    simp only [CivilDate.toEpochDay?_ofEpochDay, Option.some.injEq] at eq
    omega

theorem boost_agree (day : Int32) (range : Boost.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (decodeWord day)) (Boost.decodeCpp? day.toInt) := by
  have lo := range.1
  have fit : -dayBias ≤ day.toInt := by change -2147468786 ≤ day.toInt; omega
  exact ⟨congrArg some ((decodeWord_exact_iff day).2 fit),
    by rw [Boost.decodeCpp?_eq, ite_eq_left range]⟩

theorem neri_agree (day : Int32) (range : NeriSchneider.DayRange day.toInt) :
    DecodeAgreement day.toInt (some (decodeWord day)) (NeriSchneider.decodeCpp? day.toInt) := by
  have lo := range.1
  have fit : -dayBias ≤ day.toInt := by change -2147468786 ≤ day.toInt; omega
  exact ⟨congrArg some ((decodeWord_exact_iff day).2 fit),
    by rw [NeriSchneider.decodeCpp?_eq, ite_eq_left range]⟩

theorem article2_error (day : Int32) :
    decodedEpochDayError (some (decodeWord day)) (some (Joffe.article2Word day)) =
      some (if -dayBias ≤ day.toInt then 0 else 4294967296) := by
  rw [decodeWord_eq, Joffe.article2Word_eq_ofEpochDay]
  by_cases lo : -dayBias ≤ day.toInt
  · simp [decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay, effectiveDay, lo]
  · simp [decodedEpochDayError, CivilDate.toEpochDay?_ofEpochDay, effectiveDay, lo]
    omega

end Silmaril.Proofs.Numeric.Gregorian.NeriSchneiderEras
