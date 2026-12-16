module

public import Silmaril.Numeric.JulianDate.Defs
import Silmaril.Numeric.Julian.Thms
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms

public section

namespace Silmaril.Proofs.Numeric.JulianDate

open Silmaril.Numeric Silmaril.Numeric.JulianDate
open Silmaril.Numeric.Gregorian.DateConversionReferences (Boost.julianDay)

theorem none_iff (x : Stamp) : encode? x = none ↔ ¬x.Valid := by
  by_cases h : 0 ≤ x.second ∧ x.second < 86400
  · simp [encode?, Stamp.Valid, h, Julian.CivilDate.toEpochDay?_eq_none_iff]
  · simp [encode?, Stamp.Valid, h]

theorem encode_decode (t : Int) : encode? (decode t) = some t := by
  have bounds : 0 ≤ (t - epoch) % 86400 ∧ (t - epoch) % 86400 < 86400 := by omega
  simp only [decode, encode?, ite_eq_left bounds, Julian.CivilDate.toEpochDay?_ofEpochDay,
    Option.map_some, Option.some.injEq]
  omega

theorem some_iff (x : Stamp) (t : Int) : encode? x = some t ↔ decode t = x := by
  refine ⟨?_, fun h => h ▸ encode_decode t⟩
  intro h
  rcases x with ⟨date, sec⟩
  unfold encode? at h
  split at h
  · rename_i bounds
    obtain ⟨d, hd, ht⟩ := Option.map_eq_some_iff.mp h
    change 0 ≤ sec ∧ sec < 86400 at bounds
    change epoch + d * 86400 + sec = t at ht
    have day : (t - epoch) / 86400 = d := by omega
    have second : (t - epoch) % 86400 = sec := by omega
    simp only [decode, day, second, Julian.CivilDate.ofEpochDay_toEpochDay? hd]
  · contradiction

theorem gregorian_noon (g : Gregorian.CivilDate) (h : g.Valid) :
    (Julian.CivilDate.ofGregorian? g).bind (fun j => encode? ⟨j, 43200⟩) =
      some (Boost.julianDay g * 86400) := by
  rw [Julian.CivilDate.ofGregorian?, Gregorian.DateConversionReferences.Boost.julianDay_exact h]
  simp [encode?, epoch]
  omega

end Silmaril.Proofs.Numeric.JulianDate
