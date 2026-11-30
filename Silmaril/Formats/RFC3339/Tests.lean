module

import Silmaril.Formats.RFC3339.Defs
import Batteries.Data.Except
meta import Silmaril.Formats.RFC3339.Defs

open Silmaril.Formats.RFC3339

private def fractionParts (value : DateTime) : Option (Nat × Nat) :=
  value.fraction.map fun fraction => (fraction.coefficient, fraction.digits.length)

-- RFC 3339 §5.8 places the 1990 insertion on December 31 in UTC.
private def insertion1990 : LeapPolicy := fun day =>
  if day = 7669 then some .insertion else none

private def leap (input : String) (policy : LeapPolicy) : Option (Except LeapError Unit) :=
  (parse input).toOption.map (·.validateLeap policy)

private def checks : List (String × Bool) := [
  -- RFC 3339 §5.8. The equivalent UTC spelling in the second example is also quoted there.
  ("RFC fractional UTC", decide ((parse "1985-04-12T23:20:50.52Z").map fractionParts =
    .ok (some (52, 2)))),
  ("RFC offset rollover", ["1996-12-19T16:39:57-08:00", "1996-12-20T00:39:57Z"].all
    fun input => decide ((parse input).map (fun v => (v.utcMinute, v.second.val)) =
      .ok (14184039, 57))),
  ("RFC historical whole-minute offset", decide (
    (parse "1937-01-01T12:00:27.87+00:20").map (fun v => (v.offset, fractionParts v)) =
      .ok (.ahead ⟨20, by decide⟩, some (87, 2)))),
  ("RFC leap in UTC", decide (leap "1990-12-31T23:59:60Z" insertion1990 = some (.ok ()))),
  ("RFC leap to the west", decide (leap "1990-12-31T15:59:60-08:00" insertion1990 = some (.ok ()))),
  -- RFC 3339 §§4.3, 5.6–5.7. Authored boundary and mutation vectors.
  ("lowercase t and z", decide (parse "1970-01-01t00:00:00z" = parse "1970-01-01T00:00:00Z")),
  -- RFC 4287 §3.3 examples and lowercase mutations for the tag 0 case profile.
  ("Atom example", decide ((parseUppercase "2003-12-13T18:30:02.25+01:00").map fractionParts =
    .ok (some (25, 2)))),
  ("uppercase T required", decide (parseUppercase "2003-12-13t18:30:02Z" = .error .syntax)),
  ("uppercase Z required", decide (parseUppercase "2003-12-13T18:30:02z" = .error .syntax)),
  ("Z form", decide ((parse "1970-01-01T00:00:00Z").map DateTime.offset = .ok .z)),
  ("positive zero", decide ((parse "1970-01-01T00:00:00+00:00").map DateTime.offset =
    .ok (.ahead ⟨0, by decide⟩))),
  ("unknown offset", decide ((parse "1970-01-01T00:00:00-00:00").map DateTime.offset =
    .ok .unknownLocal)),
  ("unknown offset gives UTC fields", decide (
    (parse "1969-12-31T23:59:00-00:00").map DateTime.utcMinute = .ok (-1))),
  ("long exact fraction", decide (
    (parse "1970-01-01T00:00:00.000000000123456789012345678900Z").map fractionParts =
    .ok (some (123456789012345678900, 30)))),
  ("absent fraction", decide ((parse "1970-01-01T00:00:00Z").map fractionParts = .ok none)),
  ("explicit zero fraction", decide ((parse "1970-01-01T00:00:00.000Z").map fractionParts =
    .ok (some (0, 3)))),
  ("year zero leap day", decide ((parse "0000-02-29T00:00:00Z").map (·.date.year) = .ok 0)),
  ("four-digit ceiling", decide ((parse "9999-12-31T23:59:59-00:01").map (·.date.year) = .ok 9999)),
  ("UTC can precede year zero", decide (
    (parse "0000-01-01T00:00:00+00:01").map DateTime.utcEpochDay = .ok (-719529))),
  ("century common year", decide (parse "1900-02-29T00:00:00Z" = .error .invalidDate)),
  ("Gregorian leap year", decide ((parse "2000-02-29T00:00:00Z").map (·.date.day) = .ok 29)),
  ("April 31", decide (parse "2024-04-31T00:00:00Z" = .error .invalidDate)),
  ("hour 24", decide (parse "1970-01-01T24:00:00Z" = .error .invalidTime)),
  ("minute 60", decide (parse "1970-01-01T00:60:00Z" = .error .invalidTime)),
  ("second 61", decide (parse "1970-01-01T00:00:61Z" = .error .invalidTime)),
  ("largest numeric offset", decide ((parse "1970-01-01T00:00:00+23:59").map DateTime.utcMinute =
    .ok (-1439))),
  ("offset hour 24", decide (parse "1970-01-01T00:00:00+24:00" = .error .invalidOffset)),
  ("offset minute 60", decide (parse "1970-01-01T00:00:00-00:60" = .error .invalidOffset)),
  ("leap to the east across midnight", decide (
    leap "1991-01-01T05:29:60.125+05:30" insertion1990 = some (.ok ()))),
  ("leap marker without policy coverage", decide (
    leap "1990-12-31T23:59:60Z" (fun _ => none) = some (.error .uncovered))),
  ("59 needs coverage at month end", decide (
    leap "1990-12-31T23:59:59Z" (fun _ => none) = some (.error .uncovered))),
  ("reject :60 in an ordinary boundary minute", decide (
    leap "1990-12-31T23:59:60Z" (fun _ => some .ordinary) = some (.error .invalidSecond))),
  ("reject :60 outside the final UTC minute", decide (
    leap "1990-12-31T23:59:60+00:01" insertion1990 = some (.error .invalidSecond))),
  ("reject :60 at midnight before a non-month-start", decide (
    leap "1990-12-30T23:59:60Z" (fun _ => some .insertion) = some (.error .invalidSecond))),
  -- Hypothetical negative leap per RFC 3339 §5.7.
  ("deletion omits :59", decide (
    leap "1991-01-01T00:59:59+01:00" (fun _ => some .deletion) = some (.error .invalidSecond))),
  ("deletion retains :58", decide (
    leap "1991-01-01T00:59:58+01:00" (fun _ => some .deletion) = some (.ok ()))),
  ("mid-month :59 without coverage", decide (
    leap "1990-12-30T23:59:59Z" (fun _ => none) = some (.ok ()))),
  ("reject whole-input syntax mutations", [
    "1970-01-01T00:00:00Z\n", " 1970-01-01T00:00:00Z", "1970-01-01T00:00:00+00:00foo",
    "1970-01-01T00:00:00", "1970-01-01T00:00:00.Z", "1970-01-01T00:00:00,1Z",
    "1970-01-01T00:00:00.１Z", "１９70-01-01T00:00:00Z", "1970-01-01T00:00:00+0000",
    "1970-01-01T00:00:00+00:00:00", "+01970-01-01T00:00:00Z", "10000-01-01T00:00:00Z",
    "1970-01-01 00:00:00Z", "1970-01-01T00:00Z", "1970-01-01T00:00:000Z",
    "19700101T000000Z", "1970-001T00:00:00Z", "1970-W01-4T00:00:00Z",
    -- An IXDTF extension from RFC 9557 §5.
    "1996-12-19T16:39:57-08:00[America/Los_Angeles]"
  ].all fun input => decide (parse input = .error .syntax))
]

#guard checks.all Prod.snd

public def main : IO Unit := do
  for (label, passed) in checks do
    unless passed do throw (IO.userError label)
  IO.println s!"RFC 3339: {checks.length} regression checks passed"
