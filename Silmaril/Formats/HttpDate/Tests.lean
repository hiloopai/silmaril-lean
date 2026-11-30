module

import Silmaril.Formats.HttpDate.Defs
meta import Silmaril.Formats.HttpDate.Defs

open Silmaril.Formats.HttpDate

private def exampleUtc : UtcDateTime := ⟨⟨1994, 11, 6⟩, ⟨8, 49, 37⟩⟩
private def recipient : Profile := .recipient ⟨⟨2024, 1, 1⟩, ⟨0, 0, 0⟩⟩

-- All three published RFC 9110 §5.6.7 examples, against the pinned edition.
private def imf := "Sun, 06 Nov 1994 08:49:37 GMT"
private def old := "Sunday, 06-Nov-94 08:49:37 GMT"
private def ctime := "Sun Nov  6 08:49:37 1994"

#guard parse? recipient imf = some exampleUtc
#guard parse? recipient old = some exampleUtc
#guard parse? recipient ctime = some exampleUtc
#guard parse? recipient "Sun Nov 06 08:49:37 1994" = some exampleUtc
#guard parse? .imfFixdate old = none
#guard parse? .imfFixdate ctime = none
#guard render? exampleUtc = some imf
#guard ((parse? recipient old).bind render?) = some imf
#guard exampleUtc.nominalSecond? = some 784111777

-- The weekday follows the Gregorian date even across an ISO week-year boundary.
#guard parse? .imfFixdate "Fri, 01 Jan 2021 00:00:00 GMT" =
  some ⟨⟨2021, 1, 1⟩, ⟨0, 0, 0⟩⟩
#guard render? ⟨⟨2021, 1, 1⟩, ⟨0, 0, 0⟩⟩ = some "Fri, 01 Jan 2021 00:00:00 GMT"

-- Strict grammar and the §5.5 boundary adapter.
#guard parse? .imfFixdate (" \t" ++ imf ++ "\t ") = none
#guard parseFieldLineValue? .imfFixdate (" \t" ++ imf ++ "\t ") = some exampleUtc
#guard parseFieldLineValue? .imfFixdate (imf ++ "\r\n") = none
#guard parseFieldLineValue? .imfFixdate ("\u00A0" ++ imf) = none
#guard parse? recipient (imf ++ " extra") = none
#guard parse? recipient "Sun, 06 Nov 1994 08:49:37 gmt" = none
#guard parse? recipient "Sun, 06 Nov 1994 08:49:37 UTC" = none
#guard parse? recipient "sun, 06 nov 1994 08:49:37 GMT" = none
#guard parse? recipient "Sun,\t06 Nov 1994 08:49:37 GMT" = none
#guard parse? recipient "Sun Nov 6 08:49:37 1994" = none
#guard parse? recipient "Sun, 6 Nov 1994 08:49:37 GMT" = none

-- Calendar validation is distinct from the two/four-digit wire fields.
#guard (parseSyntax? "Thu, 29 Feb 1900 00:00:00 GMT").isSome
#guard parse? recipient "Thu, 29 Feb 1900 00:00:00 GMT" = none
#guard parse? recipient "Tue, 29 Feb 2000 00:00:00 GMT" =
  some ⟨⟨2000, 2, 29⟩, ⟨0, 0, 0⟩⟩
#guard parse? recipient "Mon, 06 Nov 1994 08:49:37 GMT" = none
#guard parse? recipient "Sun, 00 Nov 1994 08:49:37 GMT" = none
#guard parse? recipient "Sun, 06 Nov 1899 08:49:37 GMT" = none
#guard parse? recipient "Sun, 06 Nov 1994 24:00:00 GMT" = none
#guard parse? recipient "Sun, 06 Nov 1994 23:58:60 GMT" = none
#guard parse? recipient "Sun, 06 Nov 1994 23:59:61 GMT" = none
#guard parse? recipient "Sat, 31 Dec 2016 23:59:60 GMT" =
  some ⟨⟨2016, 12, 31⟩, ⟨23, 59, 60⟩⟩
#guard render? ⟨⟨2016, 12, 31⟩, ⟨23, 59, 60⟩⟩ = some "Sat, 31 Dec 2016 23:59:60 GMT"
#guard (parse? recipient "Sat, 31 Dec 2016 23:59:60 GMT").bind UtcDateTime.nominalSecond? = none
-- A civil leap label is retained even when no insertion is asserted.
#guard (parse? recipient "Thu, 29 Feb 2024 23:59:60 GMT").isSome

-- The full timestamp decides the strict cutoff, including the when-equal case.
private def cutoffProfile : Profile := .recipient ⟨⟨2044, 11, 6⟩, ⟨8, 49, 37⟩⟩

#guard parse? cutoffProfile "Saturday, 06-Nov-94 08:49:36 GMT" =
  some ⟨⟨2094, 11, 6⟩, ⟨8, 49, 36⟩⟩
#guard parse? cutoffProfile "Saturday, 06-Nov-94 08:49:37 GMT" =
  some ⟨⟨2094, 11, 6⟩, ⟨8, 49, 37⟩⟩
#guard parse? cutoffProfile "Sunday, 06-Nov-94 08:49:38 GMT" =
  some ⟨⟨1994, 11, 6⟩, ⟨8, 49, 38⟩⟩
#guard parse? cutoffProfile old = none
#guard parse? (.recipient ⟨⟨2099, 8, 2⟩, ⟨0, 0, 0⟩⟩) "Friday, 01-Jan-00 00:00:00 GMT" =
  some ⟨⟨2100, 1, 1⟩, ⟨0, 0, 0⟩⟩
#guard cutoff ⟨⟨2048, 2, 29⟩, ⟨12, 0, 0⟩⟩ = ⟨⟨2098, 2, 28⟩, ⟨12, 0, 0⟩⟩
#guard parse? (.recipient ⟨⟨2048, 2, 29⟩, ⟨12, 0, 0⟩⟩) "Saturday, 28-Feb-98 12:00:01 GMT" =
  some ⟨⟨1998, 2, 28⟩, ⟨12, 0, 1⟩⟩
-- Neither a mismatching weekday nor an invalid date retries a previous century.
#guard parse? (.recipient ⟨⟨2051, 1, 1⟩, ⟨0, 0, 0⟩⟩) "Tuesday, 29-Feb-00 00:00:00 GMT" = none
#guard parse? (.recipient ⟨⟨2024, 2, 30⟩, ⟨0, 0, 0⟩⟩) old = none
