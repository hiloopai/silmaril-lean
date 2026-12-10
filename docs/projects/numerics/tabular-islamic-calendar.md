# Tabular Islamic calendar and related profiles

The [definitions][defs] implement van Gent’s scheme II with a separately
supplied epoch on the [shared day index][day-index]. The Friday setting labels
Julian 622-07-16 and proleptic Gregorian 0622-07-19 as 1 Muḥarram 1 AH.
Valid labels have an unbounded integer year of at least 1 AH and one-based
month and day fields. Each `DayIndex` at or after the chosen epoch has exactly
one valid label. A date label carries no clock time, observer, or zone.

| Profile and settings | Epoch or reference label | Day or observer convention | Intercalation or month rule | Coverage and provenance |
| --- | --- | --- | --- | --- |
| Tabular Islamic, van Gent II with Friday anchor | 1 Muḥarram 1 AH = Julian 622-07-16 = proleptic Gregorian 0622-07-19 | Integer civil day labels on `DayIndex` | Alternating 30 and 29 days. Eleven leap years per 30 years add day 30 to month 12. | Implemented and proved. The tests check the full cycle’s leap residues, date boundaries, and both epoch labels. [Van Gent’s variants][variants] · [Fourmilab converter][fourmilab] · [Lean checks][tests] |
| Other tabular Islamic settings | Van Gent also gives the Thursday anchor, Julian 622-07-15 | Tabular labels; anchor and leap rule are separate settings | I has a leap day in year 15 where II uses year 16. III is the Fāṭimid scheme, IV has a distinct pattern, and the Ottoman and Southeast Asian eight-year scheme has a different cycle. | The tests distinguish years 15 and 16 of scheme II and exercise an alternate anchor input. The other named settings have no dedicated API or coverage claim. [Van Gent’s variants][variants] |
| Singapore official dates (MUIS) | 1 Syawal 1443 AH = 2022-05-03; 1 Syawal 1446 AH = 2025-03-31 | In 2022, clouds prevented a positive local sighting despite positive foreign reports. The 2025 announcement used calculation for Singapore. | Month starts use the announced local determination. | Deferred. Both linked MUIS announcements returned HTTP 403 during source verification. [MUIS 2022][muis-2022] · [MUIS 2025][muis-2025] |
| Saudi Umm al-Qura | AH; an edition or range is needed for each date | Historical editions use different time and location criteria, including sunset and moonset at Mecca in later editions | Month-start criteria vary by edition. | Deferred. Van Gent describes the editions and qualifies some early rules. [Van Gent’s Umm al-Qura history][umm-al-qura] |
| Fixed Hebrew and historical month declaration | Fixed Hebrew AM. Tishri year boundary and Nisan-based month numbering. | Religious observance begins the preceding evening. The Mishnah describes a separate historical declaration procedure. | Fixed calendar uses Adar II, postponements, and variable month lengths. | Deferred. Hebcal’s computed 1 Tishrei 5786 is 2025-09-23. The Mishnah is evidence for the procedure, with no historical conversion established here. [Hebcal][hebcal] · [Mishnah Rosh Hashanah 2:7][mishnah] |
| Hong Kong Observatory 2025 table and PRC standard GB/T 33661-2017 | 2025-06-25 starts month six, 2025-07-25 starts intercalary month six, and 2025-08-23 starts month seven. | HKO’s published Gregorian civil date labels on `DayIndex` | The English table repeats “6th Lunar Month”; the Traditional Chinese table explicitly labels July 25 閏六月. | The [record adapter][record-adapter], [HKO exemplar][hko-exemplar], and [Lean checks][hko-checks] cover these three month starts. Other days within the example window carry no evidence. The model makes no predictions or claims of normative equivalence. The PRC citation supplies registry metadata. [HKO English table][hko] · [HKO Traditional Chinese table][hko-zh] · [PRC registry][prc] |
| Indian pañcāṅga profiles | Era and locality are profile inputs. The Drik Panchang example is 2025-02-27, geoname ID 1261481. | Local sunrise and tithi; the location matters | Amānta and pūrṇimānta use different month boundaries. | Deferred. The linked modern computed example returned HTTP 403 during source verification. Official rules remain unverified. [Drik Panchang][drik] |
| Babylonian historical dates | Ruler and regnal year; Western labels require a chronology and synchronization | First crescent and sunset convention | Intercalary Ulūlu or Addaru, with practice depending on period | Deferred. Attested readings, editorial restorations, and Western synchronizations have different evidentiary status. [Parker and Dubberstein, ISAC][isac] · [Gaugamela tablet translation, Livius][livius] |

## Conversion laws and checks

The [theorems][thms] prove validity checks for the two conversion domains,
round trips for all days from the chosen epoch, and injectivity on successfully
encoded AH labels. The Gregorian and Julian relabelings use their existing
`DayIndex` laws. The same proofs cover ISO ordinal and week labels by composing
with `Gregorian.OrdinalDate` and `Gregorian.WeekDate`. Reverse conversions
require a valid source label at or after the chosen AH epoch. The year-start
and leap-rule theorems show that 30 years shift the day index by 10,631 days
and preserve the leap status.

The tests check adjacent months, the last day of common and leap years, the
cycle boundary, invalid AH and Western labels, pre-epoch rejection, and a
large AH year. Fourmilab’s published calendar converter independently gives
Julian day 1948439.5 for the Friday anchor. Its Julian and Gregorian
conversions give the two labels above. Its Gregorian 1970-01-01 value is
2440587.5, making the shared index −492148 (Rata Die 227015). Fourmilab is
cited here for the epoch and Western labels. [Fourmilab source][fourmilab-js]

| Source bytes used for the implemented profiles | SHA-256 |
| --- | --- |
| [Van Gent, tabular variants][variants] | `1a22930e543e4b795619ac90b111f6fb73981ddef4ed3c4cf550e70544806e08` |
| [Fourmilab, `calendar.js`][fourmilab-js] | `520b3eb53fdae01bae82f096bfc27b80c0fc4f161120cf7fb8fab62f87d81b08` |
| [Fourmilab, `astro.js`][fourmilab-helper], which supplies the converter’s `mod` function | `0053ee845d17336cfa9fbd7f55620df44baed5b01c2a0ff498947be416315ece` |
| [HKO 2025 English table][hko] | `e11ba9a4d1fcde4d09570871149d3eea329d3a92a1b79be814d3f7313ae3fa50` |
| [HKO 2025 Traditional Chinese table][hko-zh] | `7a2803584dcd12a38a13e3710e643369996f59e690d684b9e3705fc5e988ebc2` |

```sh
lake build --wfail +Silmaril.Numeric.Calendar.TabularIslamic.Thms +Silmaril.Numeric.Calendar.TabularIslamic.Tests
scripts/check-layout.sh
```

[defs]: ../../../Silmaril/Numeric/Calendar/TabularIslamic/Defs.lean
[thms]: ../../../Silmaril/Numeric/Calendar/TabularIslamic/Thms.lean
[tests]: ../../../Silmaril/Numeric/Calendar/TabularIslamic/Tests.lean
[day-index]: julian-chronology.md
[variants]: https://webspace.science.uu.nl/~gent0113/islam/islam_tabcal_variants.htm
[fourmilab]: https://www.fourmilab.ch/documents/calendar/#islamic
[fourmilab-js]: https://www.fourmilab.ch/documents/calendar/calendar.js
[fourmilab-helper]: https://www.fourmilab.ch/documents/calendar/astro.js
[muis-2022]: https://www.muis.gov.sg/resources/media-releases/2-may-22-syawal-clarification-by-the-office-of-the-mufti_eng/
[muis-2025]: https://www.muis.gov.sg/resources/media-releases/announcement-by-mufti-for-the-month-of-syawal-1446h--2025--for-singapore/
[umm-al-qura]: https://webspace.science.uu.nl/~gent0113/islam/ummalqura_rules.htm
[hebcal]: https://www.hebcal.com/holidays/rosh-hashana-2025
[mishnah]: https://www.mishnah.org/learn/rosh-hashanah/2/7/
[hko]: https://www.hko.gov.hk/en/gts/time/calendar/text/files/T2025e.txt
[hko-zh]: https://www.hko.gov.hk/tc/gts/time/calendar/text/files/T2025c.txt
[record-adapter]: ../../../Silmaril/Machine/CalendarRecord/Thms.lean
[hko-exemplar]: ../../../Silmaril/Machine/CalendarRecord/HKO2025.lean
[hko-checks]: ../../../Silmaril/Machine/CalendarRecord/Checks.lean
[prc]: https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=E107EA4DE9725EDF819F33C60A44B296
[drik]: https://www.drikpanchang.com/panchang/day-panchang.html?date=27/02/2025&geoname-id=1261481
[isac]: https://isac.uchicago.edu/publications/babylonian-chronology-626-bc-ad-45
[livius]: https://www.livius.org/sources/content/oriental-varia/a-contemporary-account-of-the-battle-of-gaugamela/
