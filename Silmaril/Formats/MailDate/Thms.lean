module

public import Silmaril.Formats.MailDate.Defs
import Silmaril.Proofs.Formats.MailDate.Correctness

public section

namespace Silmaril.Formats.MailDate

/-- The parsed body has a valid date, clock and zone. Its entire remainder is CFWS. -/
theorem parse?_iff (profile : Profile) (input : String) (value : DateTime) :
    parse? profile input = some value ↔
      ∃ rest, (Internal.dateTime profile).run input.toList = some (value, rest) ∧
        Internal.trailingCfws rest 0 false = true ∧ value.Valid :=
  Proofs.Formats.MailDate.parse?_iff profile input value

/-- The numeric zone follows the signed offset equation. Only minus zero
    leaves the local offset unspecified. -/
theorem numericZone?_spec (negative : Bool) (hour minute : Nat) (zone : Zone)
    (h : numericZone? negative hour minute = some zone) :
    hour < 100 ∧ minute < 60 ∧
      zone.offsetMinutes = (if negative then -1 else 1) * ((hour : Int) * 60 + minute) ∧
      (zone.localOffsetMinutes? = none ↔ negative = true ∧ hour = 0 ∧ minute = 0) :=
  Proofs.Formats.MailDate.numericZone?_spec negative hour minute zone h

/-- The nominal projection subtracts the stated offset from an ordinary
    second. Leap labels and minute-only inputs have no such projection. -/
theorem nominalUtcSecond?_iff (value : DateTime) (result : Int) :
    value.nominalUtcSecond? = some result ↔
      ∃ second day, value.time.second = some second ∧ second < 60 ∧ value.Valid ∧
        value.date.toEpochDay? = some day ∧
        result = day * 86400 + (value.time.clock.minuteOfDay : Int) * 60 + second -
          value.zone.offsetMinutes * 60 :=
  Proofs.Formats.MailDate.nominalUtcSecond?_iff value result

end Silmaril.Formats.MailDate
