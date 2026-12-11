# Fixed Hebrew civil calendar

The profile assigns deterministic whole-day labels to Anno Mundi (AM) years 1
and later. Month numbers start at Nisan (1); the AM year turns at Tishri (7)
after Elul (6). Month 12 is Adar (29 days) in a common year and Adar I
(30 days) in a leap year. Adar II (13) has 29 days in a leap year and falls
immediately before Nisan. The profile's inputs are a date label and a civil
epoch. Molad parts and weekdays are arithmetic rule inputs.

## Rules and provenance

- The mean month is 29 days, 12 hours and 793 parts at 1,080 parts per hour.
  The AM 1 Tishri molad is on Monday at 5 hours and 204 parts. Seven of the 19
  years in each cycle have a leap month, in years 3, 6, 8, 11, 14, 17 and 19.
  The four postponements are Molad Zaken (18 hours or later), GaTRaD
  (Tuesday at 9 hours and 204 parts or later in a common year), BeTuTaKPaT
  (Monday at 15 hours and 589 parts or later after a leap year), and Lo ADU
  Rosh (move a resulting Sunday, Wednesday or Friday start one day forward).
  [Maimonides, *Mishneh Torah*, Sanctification of the New Month, 6:2–3](https://www.sefaria.org/Mishneh_Torah%2C_Sanctification_of_the_New_Month.6.2-3?lang=bi) · [6:8–11](https://www.sefaria.org/Mishneh_Torah%2C_Sanctification_of_the_New_Month.6.8-11?lang=bi) · [7:1–6](https://www.sefaria.org/Mishneh_Torah%2C_Sanctification_of_the_New_Month.7.1-6?lang=bi) · [Hebcal hdate, intercalation and postponement arithmetic](https://github.com/hebcal/hdate/blob/a89b01f4268ad216f689159204094d06c5bae4ef/hdate.go#L131-L247)
- Consecutive Tishri starts determine the year length. A deficient, regular or
  complete common year has 353, 354 or 355 days respectively; a leap year
  adds 30 days. Cheshvan has 30 days only in a complete year. Kislev has
  29 days only in a deficient year. Fourmilab's independently structured
  algorithm uses adjacent-year corrections in `hebrew_delay_1` and
  `hebrew_delay_2` and derives month lengths in `hebrew_month_days`.
  [Fourmilab Hebrew calendar](https://www.fourmilab.ch/documents/calendar/#hebrew) · [Fourmilab calendar.js](https://www.fourmilab.ch/documents/calendar/calendar.js)
- Fourmilab identifies the first civil label as Monday, October 7, 3761 BCE
  Julian. Its prose also prints JD 347995.5, the value used for the internal
  `HEBREW_EPOCH` constant. Evaluating `hebrew_to_jd(1, 7, 1)` includes the
  formula's day and final increment and yields **JD 347997.5**. Hebcal's
  Rata Die formula adds `elapsedDays(1) = 1` to its constant `−1373428`,
  yielding the same Rata Die label **−1373427**. This is DayIndex
  **−2092590**, proleptic Gregorian astronomical **−3760-09-07**. The Lean
  epoch parameter denotes 1 Tishri AM 1 itself. Supplying a different epoch
  translates all labels by the same offset and keeps the rule weekdays fixed.
  [Fourmilab epoch and converter](https://www.fourmilab.ch/documents/calendar/#hebrew) · [Hebcal hdate, fixed-day formula](https://github.com/hebcal/hdate/blob/a89b01f4268ad216f689159204094d06c5bae4ef/hdate.go#L239-L247) · [Hebcal year 1 test](https://github.com/hebcal/hdate/blob/a89b01f4268ad216f689159204094d06c5bae4ef/elapsed_test.go#L9-L23)

Fourmilab marks its page and JavaScript public domain. The inspected bytes
have SHA-256 digests below. Hebcal hdate is pinned by commit and links to its
[GPLv2 license](https://github.com/hebcal/hdate/blob/a89b01f4268ad216f689159204094d06c5bae4ef/LICENSE).
The Lean implementation expresses the calendar rules in integer arithmetic and
records computed example values. Source code and translations stay at their
published locations.

| Fourmilab file | SHA-256 |
| --- | --- |
| `index.html` at `/documents/calendar/` | `a11aeedb0fcb331c9f34db2e7930d08bae359171bd5aec6d88d7688708fa20bf` |
| `calendar.js` | `520b3eb53fdae01bae82f096bfc27b80c0fc4f161120cf7fb8fab62f87d81b08` |
| `astro.js` (converter's modular arithmetic and weekday helpers) | `0053ee845d17336cfa9fbd7f55620df44baed5b01c2a0ff498947be416315ece` |

## Day index and evidence

The forward conversion validates the AM year and fields, then adds the
within-year offset to the first Tishri day. Lean proves that each year has one
of the six permitted lengths, that invalid labels are rejected, and that each
day at or after the specified epoch has exactly one label in the reverse
relation. The reverse API
is relational. Gregorian, Gregorian ordinal and ISO week relabeling use the
same DayIndex, with Gregorian 1970-01-01 at day zero. The proofs concern the
Lean model. Source agreement is checked by arithmetic inspection and examples.

| AM label or transition | Civil result checked in Lean | Independent evidence |
| --- | --- | --- |
| 1 Tishri AM 1 | Julian 3761 BCE October 7; Gregorian −3760-09-07 | [Fourmilab epoch and converter](https://www.fourmilab.ch/documents/calendar/#hebrew) |
| 29 Adar to 1 Nisan 5783 | 2023-03-22 to 2023-03-23 | [Hebcal 29 Adar](https://www.hebcal.com/converter?cfg=json&h2g=1&hy=5783&hm=Adar&hd=29) · [Fourmilab converter](https://www.fourmilab.ch/documents/calendar/#hebrew) |
| 30 Adar I to 1 Adar II 5784 | 2024-03-10 to 2024-03-11 | [Hebcal 30 Adar I](https://www.hebcal.com/converter?cfg=json&h2g=1&hy=5784&hm=Adar1&hd=30) · [Hebcal 1 Adar II](https://www.hebcal.com/converter?cfg=json&h2g=1&hy=5784&hm=Adar2&hd=1) |
| Complete 5783 and deficient leap 5784 | 30 Cheshvan 5783 is 2022-11-24. In 5784, 29 Kislev is 2023-12-12 and 1 Tevet is 2023-12-13. | [Fourmilab converter](https://www.fourmilab.ch/documents/calendar/#hebrew) · [Hebcal year and month length tests](https://github.com/hebcal/hdate/blob/a89b01f4268ad216f689159204094d06c5bae4ef/hdate_test.go#L134-L167) · [Hebcal 1 Tevet](https://www.hebcal.com/converter?cfg=json&h2g=1&hy=5784&hm=Tevet&hd=1) |
| 29 Elul 5785 to 1 Tishri 5786 | 2025-09-22 to 2025-09-23 (ordinal 2025-266, ISO 2025-W39-2). Molad Zaken postpones the new year by one day. | [Hebcal 29 Elul](https://www.hebcal.com/converter?cfg=json&h2g=1&hy=5785&hm=Elul&hd=29) · [Hebcal Rosh Hashana I, 1 Tishrei 5786](https://www.hebcal.com/holidays/rosh-hashana-2025#reading-rosh-hashana-i) · [Fourmilab converter](https://www.fourmilab.ch/documents/calendar/#hebrew) |
| 1 Tishri 5766 and 5789 | DayIndex 13060 after BeTuTaKPaT and 21448 after GaTRaD followed by Lo ADU Rosh | [Fourmilab converter](https://www.fourmilab.ch/documents/calendar/#hebrew) |

Hebcal's 5786 entry is a computed civil-date example. Historical declarations,
observed practice, sunset and time-zone boundaries, and astronomical events
are outside the profile. Mishnah Rosh Hashanah 2:7 describes examination of
witnesses and a court declaration of the new month. The development assigns no
civil date to that procedure. [Mishnah Rosh Hashanah 2:7](https://www.mishnah.org/learn/rosh-hashanah/2/7/)

```sh
lake build --wfail +Silmaril.Numeric.Calendar.FixedHebrew.Thms \
  +Silmaril.Numeric.Calendar.FixedHebrew.Tests
scripts/check-layout.sh
```
