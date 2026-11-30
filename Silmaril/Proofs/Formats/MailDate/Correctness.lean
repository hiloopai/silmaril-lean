module

public import Silmaril.Formats.MailDate.Defs

public section

namespace Silmaril.Proofs.Formats.MailDate

open Silmaril.Formats.MailDate

theorem parse?_iff (profile : Profile) (input : String) (value : DateTime) :
    parse? profile input = some value ↔
      ∃ rest, (Internal.dateTime profile).run input.toList = some (value, rest) ∧
        Internal.trailingCfws rest 0 false = true ∧ value.Valid := by
  constructor
  · intro h
    obtain ⟨⟨parsed, rest⟩, read, checked⟩ := Option.bind_eq_some_iff.mp h
    change (if Internal.trailingCfws rest 0 false = true ∧ parsed.Valid then
      some parsed else none) = some value at checked
    by_cases valid : Internal.trailingCfws rest 0 false = true ∧ parsed.Valid
    · simp [valid] at checked
      subst parsed
      exact ⟨rest, read, valid⟩
    · simp [valid] at checked
  · rintro ⟨rest, read, cfws, valid⟩
    exact Option.bind_eq_some_iff.mpr ⟨(value, rest), read, by simp [cfws, valid]⟩

theorem numericZone?_spec (negative : Bool) (hour minute : Nat) (zone : Zone)
    (h : numericZone? negative hour minute = some zone) :
    hour < 100 ∧ minute < 60 ∧
      zone.offsetMinutes = (if negative then -1 else 1) * ((hour : Int) * 60 + minute) ∧
      (zone.localOffsetMinutes? = none ↔ negative = true ∧ hour = 0 ∧ minute = 0) := by
  unfold numericZone? at h
  split at h
  next bounds =>
    refine ⟨bounds.1, bounds.2, ?_⟩
    cases negative
    · simp at h
      subst zone
      simp [Zone.offsetMinutes, Zone.localOffsetMinutes?]
    · simp only [ite_true] at h
      split at h
      · rename_i zero
        cases h
        simp [Zone.offsetMinutes, Zone.localOffsetMinutes?] at *
        omega
      · rename_i nonzero
        cases h
        simp [Zone.offsetMinutes, Zone.localOffsetMinutes?]
        omega
  next => contradiction

theorem nominalUtcSecond?_iff (value : DateTime) (result : Int) :
    value.nominalUtcSecond? = some result ↔
      ∃ second day, value.time.second = some second ∧ second < 60 ∧ value.Valid ∧
        value.date.toEpochDay? = some day ∧
        result = day * 86400 + (value.time.clock.minuteOfDay : Int) * 60 + second -
          value.zone.offsetMinutes * 60 := by
  constructor
  · intro h
    obtain ⟨second, hs, checked⟩ := Option.bind_eq_some_iff.mp h
    split at checked
    next valid =>
      obtain ⟨day, hd, output⟩ := Option.bind_eq_some_iff.mp checked
      refine ⟨second, day, hs, valid.2, valid.1, hd, ?_⟩
      have equal := Option.some.inj output
      simpa [Formats.InternetDate.ClockTime.nominalSeconds, TimeOfDay.clock, hs] using equal.symm
    next => contradiction
  · rintro ⟨second, day, hs, ordinary, valid, hd, rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨second, hs, ?_⟩
    rw [ite_eq_left ⟨valid, ordinary⟩]
    refine Option.bind_eq_some_iff.mpr ⟨day, hd, ?_⟩
    simp [Formats.InternetDate.ClockTime.nominalSeconds, TimeOfDay.clock, hs]

end Silmaril.Proofs.Formats.MailDate
