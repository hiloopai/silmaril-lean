# HTTP-date and Internet Message Format date-time

## Source editions and fixtures

| Edition | Relevant sections and checked fixtures | SHA-256 of the RFC Editor plain text |
| --- | --- | --- |
| [RFC 9110, June 2022][http-txt] | [§5.5 and §5.6.3][http-field] for field whitespace, [§5.6.7][http-date] for all three literal date examples. | `21c1cdce6ab0e5509b04d84a28000836c7a087cf786efe6f04877ebfff47232a` |
| [RFC 5322, October 2008][mail-txt] | [§§2.2.3, 3.2.1–3.2.2][mail-ws] for folding and comments, [§3.3][mail-date] for the date-time fields, [§§4.1–4.3][mail-obs] for obsolete syntax. Appendix A.1.1 supplies the accepted date body. Appendix A.6.2 and A.6.3 supply rejected two-digit-year and comment-in-time bodies. §4.3 supplies the ten fixed zone offsets. | `cb459acca15a2aa895863eaeff6f1d5b9c4ca15578ae3e3706f757787a385969` |

The errata scope was checked against the RFC Editor indexes on 2026-11-30.
RFC 9110 uses the published date productions. Rejected EID 9164 concerns
equivalent Appendix A spellings for `GMT` and `date3`. RFC 5322 incorporates
verified EID 6639 (2024-05-15) for the named-zone alternative and tests its
published GMT example. EID 1908 concerns obsolete FWS, which is outside both
mail profiles. EIDs 5905 and 2726 are held for document update. Rejected EIDs
3088, 5035 and 5712 leave CFWS, the modern numeric-zone FWS and the modern FWS
production as published. Mail name tokens use the case-insensitive semantics
of [RFC 5234 §2.3][abnf-case].
[HTTP errata][http-errata] · [EID 9164][eid9164] · [Mail errata][mail-errata] · [EID 6639][eid6639]

## HTTP

Import `Silmaril.Formats.HttpDate.Defs` for the executable API. `parseSyntax?`
reads a complete, case-sensitive wire value and retains its representation
and weekday. `parse? .imfFixdate` accepts the sender form. `parse? (.recipient
reference)` also accepts RFC 850 and asctime. `render?` generates IMF-fixdate
with a calculated Gregorian weekday, fixed-width fields, the prescribed SP
and literal `GMT`. All three forms denote UTC, including the implicit zone in
asctime. The profiles implement the §5.6.7 case rule. Cache-specific
case-insensitive matching is outside their scope. [RFC 9110 §5.6.7][http-date] ·
[RFC 9111 §4.2][cache-date]

`parse?` expects an already extracted HTTP field value.
`parseFieldLineValue?` also accepts SP and HTAB at either edge of an
extracted field-line value. It leaves interior spacing subject to the date
grammar and rejects line terminators. Field-name parsing and HTTP message
framing are outside the API. [RFC 9110 §5.5][http-field] · [RFC 9112 §5][http-line]

The RFC 850 cutoff uses the caller's current UTC civil date and clock down to
the second. Add 50 calendar years with the same month, day and clock. Clamp a
February 29 anniversary to February 28 in a common year. Select the latest
year with the given last two digits whose month, day and clock coordinates
are at or before the cutoff. Equality keeps the later year. An input one
second later in the cutoff year rolls back 100 years. Century selection comes
before calendar and weekday validation, so invalid resolved dates and
mismatching weekdays fail without a retry. §5.6.7 specifies the strict
future boundary. The calendar anniversary and February clamp make that
boundary deterministic. A whole-second reference suffices for comparing
whole-second candidates. The parser reads no system clock. An invalid
reference fails RFC 850 resolution. [RFC 9110 §5.6.7][http-date]

Date semantics are Gregorian with years 1900–9999, matching the referenced
RFC 5322 lower bound and the four-digit wire width. The weekday has to match
the resolved date. Time fields have hour 0–23, minute 0–59 and second 0–60.
Second 60 is a civil label at 23:59 UTC. The date parser and renderer leave
actual leap-insertion validation to the caller and can carry a leap label
on any Gregorian day. [RFC 9110 §5.6.7][http-date] · [RFC 5322 §3.3][mail-date]

## Mail

Import `Silmaril.Formats.MailDate.Defs` and give `parse?` the field body,
excluding its field name, colon and terminal CRLF. The profiles read the
body through its end.

| Production or rule | `modern` | `namedZoneInterop` |
| --- | --- | --- |
| Optional weekday and comma | Accepted with optional leading FWS. A present weekday must match the stated local date. | Same. |
| Gregorian date and time | One or two ASCII day digits, case-insensitive month, four or more ASCII year digits and year ≥ 1900. FWS is required between day, month, year and clock. Clock punctuation is adjacent. Seconds are optional and their presence is retained. | Same. |
| Numeric zone | Required FWS, sign and four ASCII digits. Minute pair 00–59. The hour pair can be 00–99 as in §3.3. `-0000` denotes UTC with unspecified local offset. | Same. |
| Fixed names in §4.3 | Outside the profile. | `UT`, `GMT`, `EDT`, `EST`, `CDT`, `CST`, `MDT`, `MST`, `PDT`, `PST` are case-insensitive and retain their name identity. FWS before a name is optional per EID 6639. |
| Modern FWS and trailing CFWS | SP and HTAB, optionally with one CRLF per FWS production and at least one WSP following CRLF. Optional trailing CFWS may be FWS or any number of nested or adjacent comments with optional FWS. Comments take modern ASCII ctext and quoted-pair (backslash followed by VCHAR, SP or HTAB). A continuation line must contain a non-WSP character. | Same. |
| Leap labels | The local minute, minus the known UTC displacement, must be 23:59 modulo a UTC day. Actual insertion on that day remains a caller decision. | Same. |

Both profiles omit the following obsolete alternatives from §§4.1–4.3.

- `obs-day-of-week` with CFWS around the weekday, including space before its comma.
- `obs-day` with comment placement or adjacency to the month outside modern FWS.
- `obs-year` with two or three digits, comments or omitted separators.
- `obs-hour`, `obs-minute` and `obs-second` with CFWS around clock components.
- `obs-zone` single-letter military zones. Neither profile interprets a zone name as a timezone database identifier.
- `obs-FWS` with consecutive folds in one whitespace run and whitespace-only continuation lines, as well as `obs-ctext` and `obs-qp` controls. Bare CR/LF and non-ASCII comment text are rejected.

Header-wide line lengths, field-name grammar and field termination are
responsibilities of the surrounding message parser. These are scoped
date-time reader profiles. Mail generation and acceptance of the full
obsolete grammar are outside their coverage. [RFC 5322 §2.2.3][mail-ws] ·
[RFC 5322 §3.3][mail-date] · [RFC 5322 §4][mail-obs] · [EID 6639][eid6639]

## Semantic hooks and checks

Both codecs expose `Numeric.Gregorian.CivilDate` and the protocol clock
fields. The weekday check uses `Numeric.Gregorian.WeekDate.ofEpochDay`
from the public ISODate module.
HTTP's `UtcDateTime.nominalSecond?` and mail's
`DateTime.nominalUtcSecond?` give unbounded integer seconds on a nominal
86,400-second day scale. Leap labels return `none`. Mail also returns `none`
for minute-only values so the caller can make the precision decision. A
caller can inspect `Zone.localOffsetMinutes?` and the original zone
constructor before discarding provenance, including when `-0000` has a
well-defined UTC coordinate. This API leaves leap resolution,
time-scale conversion and Parquet range and precision decisions to
downstream code.

The `Thms` headers expose HTTP full-consumption, calendar and weekday
soundness, IMF rendering domain and maximal cutoff-year selection. Mail's
theorems cover the validity and entire trailing CFWS of a successful parse,
the signed zone equation and negative-zero provenance, and the exact
nominal UTC projection. The parser theorems refer to the executable grammar
and its validation boundaries. The fixtures check the published examples
and generated controls. There is no independent ABNF equivalence theorem.

```sh
lake build --wfail +Silmaril.Formats.HttpDate.Thms +Silmaril.Formats.HttpDate.Tests \
  +Silmaril.Formats.MailDate.Thms +Silmaril.Formats.MailDate.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/HttpDate/Tests.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/MailDate/Tests.lean
scripts/check-layout.sh
```

[http-txt]: https://www.rfc-editor.org/rfc/rfc9110.txt
[http-field]: https://www.rfc-editor.org/rfc/rfc9110.html#section-5.5
[http-date]: https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7
[http-errata]: https://www.rfc-editor.org/errata/rfc9110
[eid9164]: https://www.rfc-editor.org/errata/eid9164
[cache-date]: https://www.rfc-editor.org/rfc/rfc9111.html#section-4.2
[http-line]: https://www.rfc-editor.org/rfc/rfc9112.html#section-5
[mail-txt]: https://www.rfc-editor.org/rfc/rfc5322.txt
[mail-ws]: https://www.rfc-editor.org/rfc/rfc5322.html#section-2.2.3
[mail-date]: https://www.rfc-editor.org/rfc/rfc5322.html#section-3.3
[mail-obs]: https://www.rfc-editor.org/rfc/rfc5322.html#section-4.1
[mail-errata]: https://www.rfc-editor.org/errata/rfc5322
[eid6639]: https://www.rfc-editor.org/errata/eid6639
[abnf-case]: https://www.rfc-editor.org/rfc/rfc5234.html#section-2.3
