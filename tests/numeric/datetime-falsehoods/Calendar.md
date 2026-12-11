# Batch C calendar fixtures

The row IDs refer to the first post and sequel as pinned in the inventory at
`7fbac3b1245a730ce0d65114236b9fab8cf8e6d0`. This leaf uses the public Numeric
calendar APIs. Its inputs are closed Lean terms. The commands at the end of
this file check them offline after the repository's dependencies are available.
[Inventory][inventory] · [First post][first] · [Sequel][sequel]

## Gregorian dates, intervals and week partitions

F02, F03, F04, M07, M10 and M70 use the month table and leap rule from RFC 3339
§5.7 and Appendix C. The RFC describes Gregorian fields in its
four-digit format (July 2002, text SHA-256
`9ab2b8864a85dca73a88f49b0927bc7bc85f596926e4fd1890905777924e700a`). The repository chronology extends the rules to
astronomically numbered integer years. Day indices are signed counts from
Gregorian 1970-01-01. For F02 and F03, subtract the encoded first days of
successive months or years. February 2023 has indices 19389 through 19416
inclusive. The start of 2024 is 19723 and the start of 2025 is 20089.
[RFC 3339 §5.7][rfc-month] · [Appendix C][rfc-leap] · [Gregorian chronology][gregorian]

F05 uses an ideal uniform clock with one tick per second, zero offset and
86400 seconds per day. The selected readings are the two noons at
`19722 * 86400 + 43200` and one 86400-second step later. The elapsed time is
86400 seconds under these assumptions. In this clock, adding 24 hours always
changes the date, while a sufficiently wide fixed bucket can contain both
readings. F06 and F07 use ISO Monday through Sunday via the landed week-date
projection. Week keys include the week-year. F07 uses a day-preserving shift
from December 15 to January 15 as the tooltip's month-long interval. January 1
lies strictly inside this half-open interval. The literal year membership of
a named month uses the landed Gregorian month membership law. Calendars or
legal policies with alternative year starts would require their own
membership rules. [First post, items 5–7 and item 7 tooltip][first] · [ISO week API][iso] · [Gregorian month API][month]

The landed century regressions for F04 are the guards for rejecting Gregorian
1900-02-29 and encoding Gregorian 2000-02-29. M10 and M70 reuse the Julian
divisibility rule and the Gregorian century rule. The 1900-to-2000 witness
uses 25 four-year cycles. M09 uses the landed Julian-to-Gregorian regression
for 1900-02-29. Its two projections have signed day index −25496, computed by
encoding Gregorian 1900-03-13 or Julian 1900-02-29.
[Gregorian century guards][greg-tests] · [Gregorian leap law][greg-thms] · [Julian leap law][julian-thms] · [Julian century guards][julian-tests]

## British September 1752

For M08, M13, M67 and M68, use the Calendar (New Style) Act 1750, 24 Geo.
2 c. 23 §1 as enacted for the jurisdictions described there. The official
section URL ends in a literal period. The SHA-256 of the retrieved section
HTML is `ebe6c947f104c4c72fe67809698d7b14e2967ffcc33c7cd52176e011b78dc5b6`.
Section 1 makes the day after 31 December 1751 the first of 1752, replacing
the March 25 year start. It leaves the old numbering through 2 September
1752 inclusive and calls the following natural day 14 September 1752. It
specifies that the next January 1 starts 1753. [Act §1][act]

Project signed day indices from Julian 1752-01-01 (−79612) to Gregorian
1753-01-01 (−79257), inclusive for the projection. Use Julian fields through
−79367 and Gregorian fields from −79366, the index of Gregorian 1752-09-14
(`Gregorian.yearStart 1752 + 257`). The September count filters the half-open
legal year by the decoded month and checks the complete sequence
`1, 2, 14, …, 30`. The legal year occupies 355 day indices by subtracting the
two legal New Years. These are statutory civil labels and natural-day counts.
The support is this legal year and its end boundary. Adoption elsewhere,
taxation, clock transitions and elapsed SI time are outside that scope.
[Act §1][act] · [Common day index and Julian chronology][julian]

## Coptic month 13

M07 uses ICU 76.1 `CECalendar::handleComputeMonthStart` and
`CECalendar::jdToCE` in `cecal.cpp` plus
`CopticCalendar::getJDEpochOffset` in `coptccal.cpp`. The SHA-256 values of
the raw source files at tag `release-76-1` are respectively
`f21c4e43b583d63dd2575111b11397fb00a33d1789970cefbb83b2926dd7a2fe` and
`ca6bb9f318d329723abd746475869ab4712e7059e621c844f8041f29e8cd1972`.
For extended year `y` and zero-based month `m = 0…12`, ICU's month start
routine returns the preceding integer Julian day number. Add 1 to that
return value to get the index for date 1 of the month:
`1824665 + 365*y + floor(y/4) + 30*m`. Subtract the start of month 13 from
the next New Year to get `5 + floor((y+1)/4) - floor(y/4)`. This increases to
6 when `y mod 4 = 3`. For years 1738 and 1739 the last days are 2459833 and
2460199, followed by the first of years 1739 and 1740. The formula uses
mathematical integers. The runtime fixtures cover 1738–1740 and use integer
Julian day numbers independently of the signed civil day axis. ICU's field
limits, lenient parsing and timezone conversion are outside the model.
[CE calendar source][ce] · [Coptic epoch source][coptic]

## Locale rules and supplied boundaries

M09, M24 and M27 transcribe CLDR release 46
`common/supplemental/supplementalData.xml`. The SHA-256 of the raw XML is
`ba69293f856d02807ee33ec1bad067991c2289f188f67c96ab1d5f25dc96c16d`.
Parse this XML and split the `territories` attribute on whitespace to
select the following rows. Use weekday numbers 1 through 7, Monday first.
[Supplemental XML][cldr] · [LDML 46 week data][ldml]

- In `calendarPreferenceData/calendarPreference`, `EG` lists Gregorian,
  Coptic, Islamic, Islamic Civil and Islamic Tabular in that order. This
  checks a choice of chronologies available in one territory's preference
  data. The Julian/Gregorian pair checks label agreement on the day index
  independently. Actual usage or deployment of calendars by any population
  is outside the fixture. [EG calendar preference][cldr-eg]
- In `weekData/firstDay`, the default GB row is Monday and the US row is
  Sunday. GB also has a Sunday row with `alt="variant"`, outside the default
  comparison. For Wednesday 2025-04-02 (index 20180), subtract the modulo-7
  difference from the configured first weekday. The starts are 20178 and
  20177. CLDR's first day here is for a calendar page. [First-day rows][cldr-first]
- In `weekData/weekendStart` and `weekendEnd`, EG has Friday through Saturday
  and territory 001 has Saturday through Sunday. Endpoints are inclusive.
  The fixture checks membership by weekday only. [Weekend rows][cldr-weekend]

M25 narrows “morning” to a civil midnight boundary for the control. The
first-post update and linked discussion motivate a sunset boundary. The
constant 18:00 sunset, the 20:00 comparison and the epoch date are synthetic.
Use nominal seconds in a fixed-rate day and shift the label boundary 21600
seconds before midnight. Location-specific sunset calculations and religious conventions would require
further inputs.
[First-post update][first] · [Linked discussion][sunset]

## Numbering, date-field operations and software profiles

M40 uses astronomical Gregorian numbering for the literal unbounded claim.
The alternate era encoding uses positive BCE/CE magnitudes, with astronomical
0 mapping to 1 BCE. CPython 3.13.0 `datetime.date` checks the year against
`MINYEAR = 1` and `MAXYEAR = 9999`. The Lean fixture models this range on
January 1. In that Python release, `datetime.date(y, 1, 1)` raises
`ValueError` for `y` equal to −1, 0 or 10000. This comparison is about the
API's field range. [Julian and Gregorian numbering][julian] · [Python date constructor][python-doc] · [CPython check_date_args][python-src]

M45 and M46 use authored field combinations, with no claim of a deployed
incident. Both input dates are Gregorian-valid. The merged fields are
validated against the **target** year's length for the copied month. Days 1
through 28 always fit. Leap-year status does not allow February 31.
[Gregorian month table][rfc-month]

M11 proves that a Gregorian common year cannot encode February 29 as an
actual day. Excel's date-1900 profile represents its whole-day serial 60
as a fictitious label with no signed day index. The Microsoft source and
profile limits have exact pins in the landed historical-leap guide. The
Lean proof reuses `Excel.Date1900.toLabel?_eq_fictitiousLeapDay_iff` and
`Excel.Date1900.toEpochDay?_eq_none_iff`. [Source pins][history] · [Excel regression][excel-tests]

M66 narrows the generalization about successful tests to Azure's
replace-year expiry operation. Existing checked fixtures
`azure_february_28`, `azure_incident_expiry` and `azure_march_1` observe
success, rejection and success on the three adjacent dates in 2012. The
new laws use `Azure2012.expiryEpochDay?_eq_none_iff` on valid inputs from
years 1–9998 to prove success away from February 29 and refute success on all
supported dates. This models the Gregorian field operation in the incident,
without reconstructing certificate processing or general date-based
functions. [Azure source pin and bounds][history] · [Azure regressions][azure-tests]

## Reproduce the checks

```sh
lake build --wfail \
  +Silmaril.Numeric.DayIndex.ISOWeek.Thms \
  +Silmaril.Numeric.Gregorian.Thms \
  +Silmaril.Numeric.Gregorian.ISODate.Thms \
  +Silmaril.Numeric.Gregorian.Month.Thms \
  +Silmaril.Numeric.HistoricalLeapYear.Thms \
  +Silmaril.Numeric.Julian.Thms

lake build --wfail \
  +Silmaril.Numeric.Gregorian.Tests \
  +Silmaril.Numeric.Julian.Tests \
  +Silmaril.Numeric.HistoricalLeapYear.Tests

lake env lean -DautoImplicit=false -DwarningAsError=true \
  tests/numeric/datetime-falsehoods/Calendar.lean
```

To audit the named theorems, append `#print axioms` commands to a temporary
copy and run the same warning-strict check:

```sh
leaf=tests/numeric/datetime-falsehoods/Calendar.lean
audit=$(mktemp --suffix=.lean)
cp "$leaf" "$audit"
awk '/^theorem / { print "#print axioms Silmaril.Numeric.DateTimeFalsehoods.Calendar." $2 }' \
  "$leaf" >> "$audit"
lake env lean -DautoImplicit=false -DwarningAsError=true "$audit"
rm "$audit"
```

The three `import all Std.Time` lines expose the toolchain's implementation
of date fields for kernel reduction, as in the landed HistoricalLeapYear
regressions. These modules ship with the pinned toolchain.

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[first]: https://web.archive.org/web/20261116233710id_/https://infiniteundo.com/post/25326999628/falsehoods-programmers-believe-about-time
[sequel]: https://web.archive.org/web/20261116233739id_/https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time
[rfc-month]: https://www.rfc-editor.org/rfc/rfc3339.html#section-5.7
[rfc-leap]: https://www.rfc-editor.org/rfc/rfc3339.html#appendix-C
[iso]: ../../../Silmaril/Numeric/Gregorian/ISODate/Thms.lean
[month]: ../../../Silmaril/Numeric/Gregorian/Month/Thms.lean
[gregorian]: ../../../docs/projects/numerics/gregorian-civil-date.md
[greg-tests]: ../../../Silmaril/Numeric/Gregorian/Tests.lean#L18
[greg-thms]: ../../../Silmaril/Numeric/Gregorian/Thms.lean#L13
[julian]: ../../../docs/projects/numerics/julian-chronology.md
[julian-thms]: ../../../Silmaril/Numeric/Julian/Thms.lean#L14
[julian-tests]: ../../../Silmaril/Numeric/Julian/Tests.lean#L33
[act]: https://www.legislation.gov.uk/apgb/Geo2/24/23/section/1.
[ce]: https://github.com/unicode-org/icu/blob/release-76-1/icu4c/source/i18n/cecal.cpp#L79
[coptic]: https://github.com/unicode-org/icu/blob/release-76-1/icu4c/source/i18n/coptccal.cpp#L24
[cldr]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml
[cldr-eg]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml#L4795
[cldr-first]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml#L4829
[cldr-weekend]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml#L4878
[ldml]: https://www.unicode.org/reports/tr35/tr35-73/tr35-dates.html#Week_Data
[sunset]: https://news.ycombinator.com/item?id=4130904
[python-doc]: https://docs.python.org/release/3.13.0/library/datetime.html#datetime.date
[python-src]: https://github.com/python/cpython/blob/v3.13.0/Modules/_datetimemodule.c#L638
[history]: ../../../docs/projects/numerics/historical-leap-year.md#primary-source-pins
[excel-tests]: ../../../Silmaril/Numeric/HistoricalLeapYear/Tests.lean#L26
[azure-tests]: ../../../Silmaril/Numeric/HistoricalLeapYear/Tests.lean#L74
