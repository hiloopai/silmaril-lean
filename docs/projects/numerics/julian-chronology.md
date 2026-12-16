# Julian chronology and the common day index

`Silmaril.Numeric.DayIndex` names the unbounded signed day count already used
by `Gregorian.CivilDate.toEpochDay?` and `ofEpochDay`. Day 0 is Gregorian
1970-01-01, a Thursday, and each increment advances one civil day. Rata Die
counts the same days with Gregorian 0001-01-01 (Monday) at 1. The exact shift is
719163 days. The weekday function uses Monday = 1 through Sunday = 7 and its
shift laws apply to signed offsets. [Day-index definitions](../../../Silmaril/Numeric/DayIndex/Defs.lean)
· [Day-index laws](../../../Silmaril/Numeric/DayIndex/Thms.lean)
· [Gregorian model](gregorian-civil-date.md)

On that scale, Julian 0001-01-01 is Rata Die −1, or day index −719164. Both
chronologies are proleptic and use astronomical years, with 1 for 1 CE, 0 for
1 BCE, and −1 for 2 BCE. Julian years divisible by four are leap years. The
month and day are one-based and the day must fit the month. For example, there
is a Julian 1900-02-29, which labels the same day as Gregorian 1900-03-13.
The model applies its rules continuously through each historical adoption date.
It describes civil-day labels. Historical cutover policies, subday time scales,
Julian Day Numbers, and Julian ordinal or week-date labels are outside its
scope. [Julian definitions](../../../Silmaril/Numeric/Julian/Defs.lean)
The separate [Julian Date and clock contracts](../../ssa/call-specs.md#julian-date-and-the-clock)
add exact whole-second conversion and framed output cells.

`Julian.CivilDate.toEpochDay?` checks a candidate label and `ofEpochDay`
decodes every signed day. The decoder finds the year by floor division, then
reuses the Gregorian month layout from year 4 for a leap year or year 1 for a
common year. The proofs establish each January bracket, both inverses,
rejection exactly when the fields are invalid, the February rule, and the
next-month boundary including December. A four-year shift adds 1461 days,
and a 28-year shift preserves the weekday. `toGregorian?` and `ofGregorian?`
are inverse whenever a conversion succeeds and preserve the day index.
Consumers with a signed day count can call `Julian.CivilDate.ofEpochDay`
directly. [Julian laws](../../../Silmaril/Numeric/Julian/Thms.lean)

## Shared ISO week and ordinal dates

Wire profiles can import `Silmaril.Numeric.Gregorian.ISODate.Defs` from
`main` today. Import `Silmaril.Numeric.Gregorian.ISODate.Thms` for the
round-trip and week-count laws. Both types use the signed day index through
`toEpochDay?` and `ofEpochDay`, and their year fields use astronomical
numbering. [Definitions](../../../Silmaril/Numeric/Gregorian/ISODate/Defs.lean)
· [Theorems](../../../Silmaril/Numeric/Gregorian/ISODate/Thms.lean)

- `Gregorian.WeekDate` has fields `year : Int`, `week : Nat` and
  `weekday : Nat`. An ISO week-year starts on the Monday of the week
  containing Gregorian January 4 and ends just before the next week-year
  starts. Weeks run from 1 through 52 or 53 and weekdays from Monday (1)
  through Sunday (7). Gregorian 2021-01-01 belongs to week 53 of week-year
  2020 and has weekday 5.
- `Gregorian.OrdinalDate` has fields `year : Int` and `ordinal : Nat`.
  Its year is the Gregorian civil year. January 1 is ordinal 1 and December
  31 is ordinal 365 in a common year or 366 in a leap year.

`Silmaril.Numeric.DayIndex.ISOWeek.Thms` proves
`Gregorian.WeekDate.weekday_ofEpochDay`. The decoded week date's weekday is
`(DayIndex.weekday day).toNat` for every signed day. Consumers starting from
a day index can use the standalone arithmetic directly.
[Weekday agreement](../../../Silmaril/Numeric/DayIndex/ISOWeek/Thms.lean)

## Sources

- Nachum Dershowitz and Edward M. Reingold, *Calendrical Calculations*,
  Software: Practice and Experience 20(9), September 1990, pp. 899–928.
  Page 901 defines the absolute-day alignment and weekday rule. Pages 903–904
  give the Gregorian rule and October 1582 example. Pages 907–908 give the
  Julian leap rule and the two-day epoch offset. The Lean inverse covers all
  signed days with the proleptic rules and astronomical years. SHA-256 of the
  authors' PDF is
  `c657d3b715222e837b3468a7afac948f89f2e310a82f00d1d3a8f2111bc62c69`.
  [Author-hosted PDF](https://reingold.co/cc-paper.pdf)
- W3C, *XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes*,
  Recommendation, 5 April 2012, §3.3.7.1, for the year-zero numbering
  convention used here. SHA-256 of the dated HTML is
  `cc2ae20cdeab02600c73fd13f1cc31dbbdd61f62aa455026fa84388b540443b8`.
  [Dated recommendation](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/datatypes.html#dateTime-value-space)

## Checks

```sh
lake build --wfail +Silmaril.Numeric.DayIndex.Thms +Silmaril.Numeric.DayIndex.ISOWeek.Thms \
  +Silmaril.Numeric.Julian.Thms +Silmaril.Numeric.Julian.Tests
```

The checks cover both epochs, signed and large offset cases, year zero, century
leap rules, invalid fields, and the two proleptic labels around October 1582.
[Lean boundary checks](../../../Silmaril/Numeric/Julian/Tests.lean)
