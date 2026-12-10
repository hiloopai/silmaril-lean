# SQLite Windows DST profiles

The Lean model covers forward UTC-to-local civil readings for New York and two
explicit Windows backend configurations. Inputs are signed Gregorian Unix
milliseconds, with 86,400 nominal seconds per day. Eastern standard time is
UTC−05:00 and daylight time is UTC−04:00. Every cutoff is inclusive on the new
offset. Spring advances at 07:00 UTC (02:00 standard time), and autumn rolls
back at 06:00 UTC (02:00 daylight time).
[Definitions](../../../Silmaril/Formats/Sqlite/DateTime/WindowsDST/Defs.lean)

## Historical reference and Windows evidence

`America/New_York` in IANA tzdata 2026f uses the US rules with a −05:00
standard offset from 1967 onward. The model uses these rules over the direct
range, with future years following that release's projection. The table gives
the season cuts at 02:00 before each change.
[IANA reference data](https://data.iana.org/time-zones/tzdb-2026f/northamerica) ·
[Release archive](https://data.iana.org/time-zones/releases/tzdata2026f.tar.gz)

| Years in scope | Spring start | Autumn stop |
| --- | --- | --- |
| 1970–1973, 1976–1986 | Last Sunday in April | Last Sunday in October |
| 1974 | January 6 | Last Sunday in October |
| 1975 | February 23 | Last Sunday in October |
| 1987–2006 | First Sunday in April | Last Sunday in October |
| 2007 onward | Second Sunday in March | First Sunday in November |

The July 8, 1986 law took effect January 1, 1987 under its deferred effective
date clause. April 27 was still the spring cut in 1986. The first spring under
the amendment began April 5, 1987. The 1974 and 1975 starts follow the emergency
law and its 1974 amendment.
[Pub. L. 99-359 §2(b), (e)](https://www.govinfo.gov/content/pkg/STATUTE-100/pdf/STATUTE-100-Pg764.pdf) ·
[Pub. L. 93-182](https://www.govinfo.gov/content/pkg/STATUTE-87/pdf/STATUTE-87-Pg707.pdf) ·
[Pub. L. 93-434](https://www.govinfo.gov/content/pkg/STATUTE-88/pdf/STATUTE-88-Pg1209.pdf)

The Energy Policy Act was enacted August 8, 2005. Section 110(b) chose the
later of one year after enactment and March 1, 2007, making March 1 the
effective date. New York remained on the old schedule for 2005 and 2006.
The first new cuts were March 11 and November 4, 2007.
[Pub. L. 109-58 §110](https://www.govinfo.gov/content/pkg/PLAW-109publ58/html/PLAW-109publ58.htm) ·
[15 U.S.C. §260a, 2006 edition and effective-date notes](https://www.govinfo.gov/content/pkg/USCODE-2006-title15/html/USCODE-2006-title15-chap6-subchapIX-sec260a.htm)

- **Updated single-rule profile.** KB931836 publishes the updated static
  `Eastern Standard Time` TZI for XP and Server 2003. The profile assumes an
  enabled backend that applies this rule to any requested year, including
  years earlier than 2007. SQLite's historical caveat describes that
  retrospective behavior. KB931836 also documents installing dynamic keys for
  registry parity with Vista. The choice of data by a specific CRT remains
  a backend assumption.
  [Archived Microsoft KB931836](https://web.archive.org/web/20070216004637/http://support.microsoft.com/kb/931836/) ·
  [Microsoft Update Catalog](https://www.catalog.update.microsoft.com/Search.aspx?q=KB931836) ·
  [SQLite caveats](https://www.sqlite.org/lang_datefunc.html#caveats_and_bugs)
- **August 2007 Vista Eastern profile.** Microsoft KB933360 publishes the
  `Eastern Standard Time\Dynamic DST` table with `FirstEntry=2006` and
  `LastEntry=2007`, also listed by KB931836 as present in Vista. Both sources
  give the same Eastern rows. Decoding the documented `REG_TZI_FORMAT` gives
  `Bias=300`, `StandardBias=0` and `DaylightBias=−60` in minutes. Both dates
  in each row are relative Sunday rules at 02:00. The 2006 row uses the first
  Sunday in April and last Sunday in October. The 2007 row uses the second
  Sunday in March and first Sunday in November.
  [Archived Microsoft KB933360](https://web.archive.org/web/20070907205206/http://support.microsoft.com/kb/933360) ·
  [Vista update in Microsoft Update Catalog](https://www.catalog.update.microsoft.com/ScopedViewInline.aspx?updateid=49b109ce-ad71-4ef8-8815-1132b4379771) ·
  [Microsoft registry layout](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/ns-timezoneapi-dynamic_time_zone_information) ·
  [Microsoft bias and relative-date encoding](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/ns-timezoneapi-time_zone_information)

The Vista profile assumes the selected backend uses the matching row in 2006
and 2007 and reuses the nearer endpoint row for other years, instantiating the
relative dates in the requested year. The bulletin supplies registry data.
The endpoint fallback and use of that table by a particular CRT are profile
assumptions. SQLite's caveat gives 1986 as the historical agreement bound.
Under the Eastern profile above, 1987 is the first full year of continuous
agreement with the New York reference. At 07:00 UTC on April 6, 1986 the
Vista profile gives 03:00 while New York was still at 02:00. The caveat's
one- and two-rule counts describe particular configurations. KB933360 itself
lists twenty year rows (2004–2023) for Israel, and Microsoft documents year
tables with variable bounds and a later API to query those bounds.
[SQLite caveats](https://www.sqlite.org/lang_datefunc.html#caveats_and_bugs) ·
[Archived Microsoft KB933360](https://web.archive.org/web/20070907205206/http://support.microsoft.com/kb/933360) ·
[Microsoft effective-years API](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/nf-timezoneapi-getdynamictimezoneinformationeffectiveyears)

The reference covers New York only. State exemptions, including Hawaii and most
of Arizona, local exceptions such as Indiana's past observance and 2006
zone changes, other Windows keys, disabled dynamic DST, `TZ` overrides, and
other builds and patch levels are outside its scope.
[15 U.S.C. §260a](https://www.govinfo.gov/content/pkg/USCODE-2006-title15/html/USCODE-2006-title15-chap6-subchapIX-sec260a.htm) ·
[U.S. DOT's 2006 Indiana final rule](https://www.govinfo.gov/content/pkg/FR-2006-01-20/pdf/06-563.pdf) ·
[Historical local rules in IANA](https://data.iana.org/time-zones/tzdb-2026f/northamerica) ·
[Microsoft CRT localtime](https://learn.microsoft.com/en-us/cpp/c-runtime-library/reference/localtime-localtime32-localtime64)

## SQLite branch and handoff

The source pin is SQLite 3.54.1, Fossil check-in
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
The raw `src/date.c` SHA-256 is
`7b37f51b1fa755be3e852e8fb17220916d4d45c77aa56c2736618da0a7f0f25f`.
In `toLocaltime`, the direct branch is the inclusive interval
1970-01-01 00:00:00.000 through 2038-01-18 00:00:00.000 UTC. It subtracts
the Unix epoch `210866760000000` from the Julian millisecond coordinate, queries
whole seconds through `osLocaltime`, then restores the original millisecond
remainder. Depending on the build, `osLocaltime` calls `localtime_r`,
`localtime_s` or `localtime`. The Lean bridge models the exact civil reading
from a supplied offset, including the remainder. It abstracts C floating-point
storage and SQL rendering and assumes the production path without an
injected test fault.
[Fossil release check-in](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[Pinned date.c](https://sqlite.org/src/file/src/date.c?ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76#ln=582-674) ·
[Raw source](https://sqlite.org/src/raw/src/date.c?ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)

`GetTimeZoneInformationForYear` is a separate Win32 API whose argument is a
local year. Microsoft's current documentation lists Vista SP1 as the minimum
supported client for this API. The Lean profiles compute with UTC year buckets.
`Season.newYear_offsets` proves that both adjacent year selections give
standard time during the five UTC hours when the years can differ. SQLite
calls the CRT with an instant. Beyond the direct
guard, it first rewrites the input year `Y` to `2000 + Y % 4` (C remainder),
calls the CRT, and subtracts the year delta from the returned year. The
rewrite can change weekdays and the selected seasonal rule. For example,
2040-03-20 becomes 2000-03-20 for the CRT query, selecting the April rule under
the Vista profile even though a direct query for 2040 selects the March rule.
[Pinned date.c](https://sqlite.org/src/file/src/date.c?ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76#ln=632-674) ·
[Microsoft local-year API](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/nf-timezoneapi-gettimezoneinformationforyear)

A SQLite evaluator can pass its post-`computeJD` UTC milliseconds minus
`210866760000000` to `localtimeDirect?` under `Direct`, and relate its CRT
response to `OffsetBackend`. The core adapter still needs to project the CRT
and SQL error observations, implement the mapped-year branch, and cover the
SQL `utc` modifier separately. The current `none` denotes either branch
exclusion or backend failure. The `Direct` guard distinguishes the two.
[Proposed SQLite host-reply interface](sqlite-datetime-seam.md#context-and-effects) ·
[SQLite evaluator boundary](../../../Silmaril/Machine/SQLite/DateTime/Institution/Defs.lean)

## Proof and regression scope

- `Profile.localtimeDirect?_ne_iff` identifies every differing direct
  civil reading by two half-open intervals bounded by the spring and fall
  cuts. In 2006, the single-rule result is one hour ahead of New York on
  [March 12 07:00, April 2 07:00) and [October 29 06:00, November 5 06:00),
  in UTC. The Vista result agrees with New York throughout those windows.
- `vista2007_agrees_since_1987` gives agreement for every admitted millisecond
  from 1987 through the direct endpoint. Before 1987 the general discrepancy
  theorem applies, with kernel-checked counterexamples in 1974, 1975 and 1986.
- `localtimeDirect?_eq_iff` characterizes equality at the civil observation
  boundary by equality of backend responses. The kernel fixtures check one
  millisecond before and at both ends of the 2006 windows, the 2005 enactment,
  the 2007 effective date and both season cuts, the older exceptions, both direct
  endpoints and adjacent excluded milliseconds, and backend failure.
  [Theorem header](../../../Silmaril/Formats/Sqlite/DateTime/WindowsDST/Thms.lean) ·
  [Kernel fixtures](../../../Silmaril/Formats/Sqlite/DateTime/WindowsDST/Tests.lean)

The 136 New York transition seconds and post-cut offsets in the direct
interval were also compared with `zdump` on `northamerica` compiled from IANA
2026f. The archive SHA-256 is
`01b4a91cec5167ed48c11e8ab78f2048cead78ce94b0cafcad0ae8c5a3044d3d`.
Windows registry evidence came from the published KB tables. Verification
covers the Lean profiles and their New York reference. Windows and SQLite
runtime behavior remain outside this verification.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.WindowsDST.Defs \
  +Silmaril.Formats.Sqlite.DateTime.WindowsDST.Thms \
  +Silmaril.Formats.Sqlite.DateTime.WindowsDST.Tests
```
