module

public import Silmaril.Numeric.Gregorian.JoffeFast32.Defs
public import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Proofs.Numeric.Gregorian.JoffeFast32.FixedWidth

/-! # Exactness of the pinned Joffe v1 conversions -/

public section

namespace Silmaril.Numeric.Gregorian.JoffeFast32

open DateConversionReferences

/-- Both narrow arithmetic branches are exact throughout the contiguous window. -/
theorem decodeNarrow_exact (branch : Branch) {day : Int} (range : NarrowRange day) :
    decodeNarrow branch day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.JoffeFast32.narrowExact branch day range

/-- Both fixed-wide arithmetic branches are exact for every signed 32-bit word. -/
theorem decodeWide_exact (branch : Branch) {day : Int} (range : Int32Range day) :
    decodeWide branch day = CivilDate.ofEpochDay day :=
  Proofs.Numeric.Gregorian.JoffeFast32.wideExact branch day range

/-- An admitted narrow input has the exact canonical result. -/
theorem decodeNarrow?_exact (branch : Branch) {day : Int} (range : NarrowRange day) :
    decodeNarrow? branch day = some (CivilDate.ofEpochDay day) := by
  simp [decodeNarrow?, range, decodeNarrow_exact branch range]

/-- An admitted wide input has the exact canonical result. -/
theorem decodeWide?_exact (branch : Branch) {day : Int} (range : Int32Range day) :
    decodeWide? branch day = some (CivilDate.ofEpochDay day) := by
  simp [decodeWide?, range, decodeWide_exact branch range]

theorem Decoder.decode?_exact (decoder : Decoder) {day : Int} (range : decoder.DayRange day) :
    decoder.decode? day = some (CivilDate.ofEpochDay day) := by
  cases decoder with
  | narrow branch => exact decodeNarrow?_exact branch range
  | wide branch => exact decodeWide?_exact branch range

/-- The common inverse is exact on valid dates whose canonical day fits Int32. -/
theorem encodeCpp?_exact {date : CivilDate} {day : Int}
    (canonical : date.toEpochDay? = some day) (range : Int32Range day) :
    encodeCpp? date = some day :=
  Proofs.Numeric.Gregorian.JoffeFast32.encodeExact canonical range

/-- Every admitted decoder result can be encoded back to its original day. -/
theorem Decoder.roundTrip (decoder : Decoder) {day : Int} (range : decoder.DayRange day) :
    (decoder.decode? day).bind encodeCpp? = some day := by
  have fit : Int32Range day := by
    cases decoder with
    | wide _ => exact range
    | narrow _ =>
      obtain ⟨lo, hi⟩ := range
      exact ⟨by omega, by omega⟩
  rw [decoder.decode?_exact range]
  exact encodeCpp?_exact (CivilDate.toEpochDay?_ofEpochDay day) fit

/-- Any decoder already proved exact for this day has zero measured error
    against an admitted Joffe v1 result. -/
theorem Decoder.decodedEpochDayError_against (decoder : Decoder) {day : Int}
    (range : decoder.DayRange day) {right : Option CivilDate}
    (exactRight : right = some (CivilDate.ofEpochDay day)) :
    decodedEpochDayError (decoder.decode? day) right = some 0 := by
  simp [decoder.decode?_exact range, exactRight, decodedEpochDayError,
    CivilDate.toEpochDay?_ofEpochDay]

/-- Each ordered pair of Joffe v1 source profiles has zero measured error
    on the intersection of its proved domains. -/
theorem decodedEpochDayError_pairwise (left right : Decoder) {day : Int}
    (hl : left.DayRange day) (hr : right.DayRange day) :
    decodedEpochDayError (left.decode? day) (right.decode? day) = some 0 :=
  left.decodedEpochDayError_against hl (right.decode?_exact hr)

/-- The Joffe v1 and Boost fixed-width decoders agree on their proved overlap. -/
theorem decodedEpochDayError_boost (decoder : Decoder) {day : Int}
    (hj : decoder.DayRange day) (hb : Boost.DayRange day) :
    decodedEpochDayError (decoder.decode? day) (Boost.decodeCpp? day) = some 0 := by
  exact decoder.decodedEpochDayError_against hj (by simp [Boost.decodeCpp?_eq, hb])

/-- The Joffe v1 and Neri–Schneider fixed-width decoders agree on their proved overlap. -/
theorem decodedEpochDayError_neriSchneider (decoder : Decoder) {day : Int}
    (hj : decoder.DayRange day) (hn : NeriSchneider.DayRange day) :
    decodedEpochDayError (decoder.decode? day) (NeriSchneider.decodeCpp? day) = some 0 := by
  exact decoder.decodedEpochDayError_against hj (by simp [NeriSchneider.decodeCpp?_eq, hn])

end Silmaril.Numeric.Gregorian.JoffeFast32
