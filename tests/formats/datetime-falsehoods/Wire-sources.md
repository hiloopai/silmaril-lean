# Infinite Undo batch W source notes

`Wire.lean` compares finite or explicitly parameterized profiles using nominal
Unix time. An instant coordinate is measured from 1970-01-01 00:00:00 UTC on
uniform 86,400-second days. A local reading uses the corresponding local
origin. The Lean checks are offline. Values labeled as authored below are
examples selected under the cited rules.

Row IDs follow the inventory at
[`7fbac3b1245a730ce0d65114236b9fab8cf8e6d0`][inventory]. The 2012-06-18
first post and 2012-06-20 sequel are also numbered in [Sussman v1.0.3][preprint],
pp. 2–3 and 5–6 for these rows. The preprint PDF SHA-256 is
`8c5a1531ebf0f4de8dc1d2eb1e329d169899043a885606c44001ae45f0fa05e0`.
The inventory pins both dated HTML captures as well.

| Rows | Source and reproduction | Domain and interpretation |
| --- | --- | --- |
| F20 | Existing `Numeric.UnixRepresentation.Endpoints` results. Signed 32-bit two's-complement values run from −2³¹ to 2³¹−1. Add one second to the upper bound for the first positive overflow. | The signed 32-bit seconds carrier has both endpoints. The physical beginning or end of time is outside this model. |
| F25, F26 | [POSIX.1-2024 `<time.h>`][timeh], `timespec.tv_sec` and `timespec.tv_nsec`, and [§4.19][posix], Seconds Since the Epoch. Authored `(0 s, 1 ns)` has denotation 1 ns, strictly between zero and either 10⁹ ns or 10⁶ ns. | Grid representability and exact rescaling. Neither clock resolution nor a physical minimum is inferred from the type. |
| F29 | [Arrow Columnar 1.5 / Apache Arrow 26.0.1][arrow], pinned `TimeUnit` and `Timestamp` in `format/Schema.fbs`. The authored payload `1000`, tagged `SECOND` or `MILLISECOND` with timezone `UTC`, yields 10¹² or 10⁹ ns. | Unit ambiguity with the kind and origin held fixed. The bare payload supplies neither the unit nor the kind or origin. |
| F30 | [Parquet Format 2.14.0 TIMESTAMP, Instant semantics][parquet], and the [repository's restricted ISO calendar text profile][calendar-text], based on [RFC 3339 §§5.6–5.7][rfc]. Authored `INT64(0)` with `MILLIS` and `isAdjustedToUTC=true` and `1970-01-01T00:00:00Z` both denote 0 ns. | The Parquet input is the signed payload after schema decoding. The text input contains a full date and a known offset. The instant alone cannot identify which encoding supplied it. |
| F31 | [Arrow `TimeUnit`][arrow] gives millisecond and nanosecond grids. [RFC 3339 §§4.3, 5.6][rfc] gives the offset spellings and a nonempty decimal fraction. Authored `.1Z` and `.100Z` in the overlap of the two Lean text profiles both yield 10⁸ ns. | Written digits and storage grid describe different aspects of precision. RFC 3339 as published in July 2002 also gives UTC fields with unknown **local** offset for `-00:00`. `Z` and `+00:00` are other offset evidence. The restricted Lean ISO profile accepts known offsets. |
| F34 | [CLDR 46 `en.xml`][en], Gregorian `dateFormats/dateFormatLength[@type='short']`, gives `M/d/yy`. [CLDR 46 `en_GB.xml`][en-gb] inherits the same path from [`en_001.xml`][en-001], where it is `dd/MM/y`. The parent is recorded in [`supplementalData.xml`][cldr] under `parentLocales`. | Take field order from CLDR. Apply both orders to the post's zero-padded `05/07/11` with the authored 2000–2099 year policy in both cases. This is a small input grammar, without claims about CLDR parsing or the locales' choice of pivot. |
| M39 | [RFC 3339 §§5.6–5.7][rfc] caps `time-hour` at `23`. [GTFS `Field Types` → `Time`][gtfs] permits values greater than `24:00:00` and supplies `25:35:00` as an example. The post's `24:12:34` computes to `24 × 3600 + 12 × 60 + 34 = 87154`. | The Lean GTFS slice takes `HH:MM:SS`. The result is seconds since service-day noon minus 12 hours. A civil midnight or instant conversion would need the service date and zone, especially on transition days. |
| M41 | [IANA tzdata 2025b][tz] `europe`, `Zone Europe/Paris`, continuing `0:09:21 - PMT 1911 Mar 11` line. The selected UTC instant is 1910-01-01 00:00:00, `−1893456000` Unix seconds. Add `9 × 60 + 21 = 561` seconds. [RFC 3339 §5.6][rfc] `time-numoffset` has minute granularity. The rounding example uses an authored `0.9996 s` on the M54 policy. | Paris refers to this release's historical profile at the selected instant. Exact minute-aligned projection preserves the seconds field and cannot express +561 s. Rounding carries into a following second under a different operation. |
| M42 | [IANA tzdata 2025b][tz] `northamerica`, `Zone America/New_York`, final `-5:00 US E%sT` line. Its `Rule US` rows for March and November give zero saving at 2025-01-01 00:00:00 UTC. Subtract `5 × 3600` from `1735689600` nominal Unix seconds. | This winter instant is covered by the selected IANA release. The Lean model applies the transcribed fixed offset at that instant. |
| M43 | [CLDR 46 supplemental `calendarData`][cldr], `calendar[@type='japanese']/eras/era[@type='236']`, pins Reiwa to 2019-05-01. [UTS #35 Part 4, Calendar Data][uts35] describes era-year numbering. January 1, 2020 is a shared day, with numeral `2020 − 2019 + 1 = 2` in Reiwa. | The Gregorian sub-day bound holds for any signed nominal second and offset of magnitude strictly less than 86400 seconds. The era example compares numerals for a single date. The Reiwa rule is used on the selected current-era day. |
| M44 | [RFC 3339 §5.6][rfc] uses `date-fullyear = 4DIGIT`. [ECMAScript 2024 §§21.4.1.32–21.4.1.32.1][ecma] defines date-only forms, signed six-digit expanded years and rejection of `-000000`. The authored `+010000-01-01` is in the expanded January 1 slice. | The literal four-digit claim holds. The expanded-year control concerns the specified grammar, without claiming all ISO profiles or JavaScript implementation extensions accept it. The Lean slice covers January 1, rather than the whole ECMAScript date grammar or `TimeClip`. |
| M48 | [Python 3.13.0 `datetime`][python], constants `MINYEAR=1` and `MAXYEAR=9999`, and `datetime.date(year, month, day)` constructor constraints. Use January 1 to isolate the year guard. | The property is scoped to Python's standard `date` and a separate unbounded proleptic Gregorian model. Other runtimes can have different bounds. |
| M50, M51 | [Landed exact and rounding contracts][unix-repr]. For milliseconds the whole-second grid is residue zero modulo 1000. Authored counts `1000` and `1001` both truncate to 1 s. At `−499 ms`, floor gives −1 s and nearest gives 0 s. Counts `1` and `499` both round to 0 s. | The nearest policy is defined here over unbounded integer counts, with ties toward positive infinity. Exact conversion and explicitly lossy display/rounding answer different requirements. |
| M52 | [Landed compact profile][packed], `YYMMDDhhmm`, fixed-width local reading with year in `[pivot, pivot + 100)`. `0001010000` is accepted at pivots 2000 and 2100 and round-trips at 2100. The same guide pins CPython 3.13.5 `%y`. [Java SE 21 `set2DigitYearStart`][java-pivot] is another documented policy. | The 2100 pivot example exercises the Lean compact codec. The cited CPython and Java behaviors motivate explicit policy, with no claim that those runtimes default to 2100. |
| M53 | [Landed ISO ordinal-date profile][ordinal] admits `YYYYDDD` and `YYYY-DDD` under selected styles. Authored `2025001` and `2025-001` each decode to year 2025, day 1. The fifth character is a decimal digit or dash, respectively. | The property concerns grammar-branch commitment from a prefix. One lookahead character distinguishes the two styles. A general requirement to backtrack does not follow. The full calendar datetime parser supports a narrower grammar. |
| M54 | [Landed exact UTC writer][writer]. Authored timestamps ending `.9994Z` and `.9996Z` share 23 characters. Round to milliseconds by `(nanoseconds + 500000) / 1000000` using Euclidean division, then call the exact writer. Outputs are 1999-12-31 23:59:59.999Z and 2000-01-01 00:00:00.000Z. | The prefix result concerns an irrevocable output before the differing digit arrives. Pre-rounding or buffering supports forward output. The published writer itself is exact on its supported range. |
| M55a | [XML Schema 1.0 Part 2, Second Edition, §§3.2.13 and 3.2.13.1][xsd-day] defines recurring `gDay` and its `---DD` form with optional timezone. The post's `---12Z` preserves day 12 and known zero offset. The authored January and February 1970 completions are 11 and 42 epoch days at midnight. | Candidate completions illustrate the missing calendar context even with a known offset. The Lean slice checks a terminal `Z` and interprets candidates at midnight. It does not implement the full value-space ordering. |
| M55b | [XML Schema 1.0 Part 2, Second Edition, §§3.2.6.1–3.2.6.2 and Appendix E][xsd-duration] allows non-normalized fields, describes partial ordering and defines calendar addition. The post's `P12Y34M56DT78H90M12.345S` gives `12 × 12 + 34 = 178` months. `78 h + 90 min = 3 d 7 h 30 min`, hence 59 days plus 27,012,345 ms. | The tested positive lexical slice has all fields present and three decimal seconds digits. For authored anchors 2000-01-01 and 2000-02-01, shift by 178 Gregorian months first to 2014-11-01 and 2014-12-01 respectively, then by 59 days to 2014-12-30 and 2015-01-29. Epoch-day differences are 5477 and 5476 before the sub-day part. The first-of-month support avoids clipping. The calculation uses uniform days, not general Appendix E addition, and implementation obligations depend on the chosen input contract. |

## Reproducing external inputs

The SHA-256 digests below cover the source bytes. For the CLDR patterns, inspect
`ldml/dates/calendars/calendar[@type='gregorian']/dateFormats` and follow the
`en_GB` parent for the inherited short pattern.

| Artifact | SHA-256 |
| --- | --- |
| [IANA tzdata2025b.tar.gz][tz] | `11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474` |
| [CLDR 46 `en.xml`][en] | `db3e463342604bd72ae4f798ecae078a37384a8620f6733b1c83ff20492c2953` |
| [CLDR 46 `en_GB.xml`][en-gb] | `ffa7ae9afd335088901a8a2b97accc5cc0bac1ccfc17ba2321c56066c9204530` |
| [CLDR 46 `en_001.xml`][en-001] | `89a31367fafda8555d1d56ca2bcaa1ba7fabdd8fbf198250c4ad66cf47e7f360` |
| [CLDR 46 `supplementalData.xml`][cldr] | `ba69293f856d02807ee33ec1bad067991c2289f188f67c96ab1d5f25dc96c16d` |
| [RFC 3339 July 2002 plain text][rfc-txt] | `9ab2b8864a85dca73a88f49b0927bc7bc85f596926e4fd1890905777924e700a` |
| [GTFS reference at `9e5344c`][gtfs] | `a678839bcf0b34f529831024450a7934a09e980c5c89d4511da98d75d31ceec0` |
| [XML Schema 1.0 Part 2 dated HTML][xsd-day] | `980de872aa2c50013d5202176eb85eef3f183a7df635fdcb6b4aa34c1c12eb72` |

After verifying and extracting the tzdata archive, run from the extracted
source directory. Reproduced with glibc `zic` 2.41 and GNU `date` 9.7.

```sh
zone_dir=$(mktemp -d)
zic -d "$zone_dir" europe northamerica
TZ=:"$zone_dir/Europe/Paris" date -d '1910-01-01 00:00:00 UTC' '+%s %F %T %::z %Z'
TZ=:"$zone_dir/America/New_York" date -d '2025-01-01 00:00:00 UTC' '+%s %F %T %::z %Z'
```

The outputs are `-1893456000 1910-01-01 00:09:21 +00:09:21 PMT` and
`1735689600 2024-12-31 19:00:00 -05:00:00 EST` respectively.

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[preprint]: https://doi.org/10.5281/zenodo.17070518
[timeh]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/time.h.html
[posix]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19
[arrow]: https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L256-L397
[parquet]: https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L361-L476
[calendar-text]: ../../../docs/projects/numerics/iso8601-calendar-profile.md
[rfc]: https://www.rfc-editor.org/rfc/rfc3339.html
[rfc-txt]: https://www.rfc-editor.org/rfc/rfc3339.txt
[tz]: https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
[cldr]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml
[en]: https://github.com/unicode-org/cldr/blob/release-46/common/main/en.xml
[en-gb]: https://github.com/unicode-org/cldr/blob/release-46/common/main/en_GB.xml
[en-001]: https://github.com/unicode-org/cldr/blob/release-46/common/main/en_001.xml
[uts35]: https://www.unicode.org/reports/tr35/tr35-73/tr35-dates.html#Calendar_Data
[gtfs]: https://github.com/google/transit/blob/9e5344c220525ede6815d941ce0f14d64810fb7d/gtfs/spec/en/reference.md#field-types
[ecma]: https://262.ecma-international.org/15.0/index.html#sec-date-time-string-format
[python]: https://docs.python.org/release/3.13.0/library/datetime.html#datetime.date
[unix-repr]: ../../../docs/projects/numerics/unix-representation.md
[packed]: ../../../docs/projects/numerics/packed-datetime.md
[java-pivot]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/text/SimpleDateFormat.html#set2DigitYearStart(java.util.Date)
[ordinal]: ../../../docs/projects/numerics/iso8601-ordinal-week-date.md
[writer]: ../../../Silmaril/Formats/ISO8601/UTCText/Thms.lean
[xsd-day]: https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/#gDay
[xsd-duration]: https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/#duration
