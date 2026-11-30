module

import Silmaril.Formats.MailDate.Defs
meta import Silmaril.Formats.MailDate.Defs

open Silmaril.Formats.MailDate

private def modern := parse? .modern
private def interop := parse? .namedZoneInterop

-- RFC 5322 Appendix A.1.1, Appendix A.6.2 and Appendix A.6.3, field bodies.
private def exampleBody := " Fri, 21 Nov 1997 09:55:06 -0600"
private def exampleValue : DateTime := ⟨some .friday, ⟨1997, 11, 21⟩, ⟨9, 55, some 6⟩, .numeric (-360)⟩

#guard modern exampleBody = some exampleValue
#guard (modern exampleBody).bind DateTime.nominalUtcSecond? = some 880127706
#guard interop " 21 Nov 97 09:55:06 GMT" = none
#guard interop " Fri, 21 Nov 1997 09(comment):   55  :  06 -0600" = none

-- Verified EID 6639 example and its adjacent-zone counterpart.
#guard (interop " Mon, 12 Jul 2021 18:32:01 GMT").map (·.zone) = some (.named .gmt)
#guard modern " Mon, 12 Jul 2021 18:32:01 GMT" = none
#guard (interop "12 jul 2021 18:32:01gMt").map (·.zone) = some (.named .gmt)
#guard (interop "12 Jul 2021 18:32:01\r\n GMT").map (·.zone) = some (.named .gmt)
#guard (["UT", "GMT", "EDT", "EST", "CDT", "CST", "MDT", "MST", "PDT", "PST"].map fun token =>
  (interop ("12 Jul 2021 18:32:01 " ++ token)).map (·.zone.offsetMinutes)) =
    [some 0, some 0, some (-240), some (-300), some (-300), some (-360),
     some (-360), some (-420), some (-420), some (-480)]
#guard interop "12 Jul 2021 18:32:01 Z" = none
#guard interop "12 Jul 2021 18:32:01 GMTx" = none
#guard interop "12 Jul 2021 18:32:01 Europe/Paris" = none

-- Offset provenance, omitted seconds, east/west rollover and the §3.3 bounds.
#guard modern "1 jan 01970 00:00 +0000" =
  some ⟨none, ⟨1970, 1, 1⟩, ⟨0, 0, none⟩, .numeric 0⟩
#guard (modern "1 Jan 1970 00:00 +0000").bind DateTime.nominalUtcSecond? = none
#guard (modern "1 Jan 1970 00:00:00 +0000").bind DateTime.nominalUtcSecond? = some 0
#guard (modern "1 Jan 1970 00:00:00 -0000").map (·.zone) = some .unknownLocalOffset
#guard (modern "1 Jan 1970 00:00:00 -0000").bind (·.zone.localOffsetMinutes?) = none
#guard (modern "1 Jan 1970 00:00:00 -0000").bind DateTime.nominalUtcSecond? = some 0
#guard (modern "Thu, 1 Jan 1970 00:00:25 +0001").bind DateTime.nominalUtcSecond? = some (-35)
#guard (modern "Wed, 31 Dec 1969 23:59:45 -0001").bind DateTime.nominalUtcSecond? = some 45
#guard (modern "1 Jan 1970 00:00:00 +9959").map (·.zone.offsetMinutes) = some 5999
#guard modern "1 Jan 1970 00:00:00 -0060" = none
#guard modern "1 Jan 1970 00:00:00 +00000" = none
#guard modern "1 Jan 1970 00:00:00+0000" = none

-- Modern FWS and trailing CFWS, including nesting and quoted-pair.
#guard modern "\tFri,\r\n 21\tNov \r\n\t1997 09:55:06 \t-0600(note (and \\) escaped)\r\n end)\t(ok)" =
  some exampleValue
#guard modern (exampleBody ++ " \r\n\t (one)(two)") = some exampleValue
#guard modern (exampleBody ++ "\t ") = some exampleValue
#guard modern (exampleBody ++ "\r\n ") = none
#guard modern (exampleBody ++ "\r\n \r\n (one)") = none
#guard modern (exampleBody ++ " (one\r\n \r\n two)") = none
#guard modern (exampleBody ++ " (é)") = none
#guard modern (exampleBody ++ " (one\\\r\n two)") = none
#guard modern (exampleBody ++ " (unclosed") = none
#guard modern (exampleBody ++ " ()extra") = none
#guard modern (exampleBody ++ String.singleton (Char.ofNat 0)) = none
#guard modern "Fri (comment), 21 Nov 1997 09:55:06 -0600" = none
#guard modern "21 (comment)Nov 1997 09:55:06 -0600" = none
#guard modern "21\n Nov 1997 09:55:06 -0600" = none
#guard modern "21\r\nNov 1997 09:55:06 -0600" = none
#guard modern "21\r\n \r\n Nov 1997 09:55:06 -0600" = none

-- Weekday is of the stated civil date. UTC leap labels retain second 60 after shift.
#guard modern "Sat, 21 Nov 1997 09:55:06 -0600" = none
#guard modern "Fri, 29 Feb 1900 09:55:06 -0600" = none
#guard modern "1 Jan 1899 00:00:00 +0000" = none
#guard (modern "29 Feb 2000 09:55:06 -0600").isSome
#guard modern "21 Nov 1997 24:00:00 -0600" = none
#guard modern "21 Nov 1997 23:60:00 -0600" = none
#guard (modern "Sun, 1 Jan 2017 00:59:60 +0100").map (·.time.second) = some (some 60)
#guard (modern "Sun, 1 Jan 2017 00:59:60 +0100").bind DateTime.nominalUtcSecond? = none
#guard modern "Sun, 1 Jan 2017 00:59:60 +0000" = none

example : numericZone? true 0 0 = some .unknownLocalOffset := by decide
