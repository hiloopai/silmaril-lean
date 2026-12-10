# Infinite Undo time falsehoods coverage ledger

This inventory assigns each numbered entry a Lean demonstration or a scoped
reading. It follows the two live ordered lists. `F01`–`F34` and
`M01`–`M79` prefix their original list numbers. The sequel restarts at 1.
Subclaims share a row and can be cited with suffixes such as `F01a` and
`F01b`. Each row has an anchor, for example [F01](#f01). Repeated claims keep
their own source IDs. New readings and theorem
links can be added to those rows as the demonstration grows.

## Source editions and corrections

| List | Original and published UTC date | Dated HTML capture | SHA-256 of capture download |
| --- | --- | --- | --- |
| F | [First post][first], 2012-06-18 | [2026-11-16 23:37:10 UTC][first-archive] | `67d65ff98b4f0e27425311cc3c2ec5c28b7c4aa600007c98aeb62b78a66e83ec` |
| M | [Sequel][more], 2012-06-20 | [2026-11-16 23:37:39 UTC][more-archive] | `c830ead5ee7b860b39a9357a88f02307d2264b3cad30ddfd2b02e4532ad05c11` |

The hashes cover the Wayback raw replay (`id_`) downloads, gzip-compressed
as served. After decompression, each post body, including its list and update
text, matched the live body retrieved on 2026-11-30. The capture dates identify
the observed edition. Publication dates come from the posts' metadata.

Noah Sussman's dated preprint v1.0.3 (title page 2025-09-05, deposited
2025-09-07) provides another stable locator. F01–F21 appear on p. 2 and
F22–F34 on p. 3. M01–M11 appear on p. 4, M12–M50 on p. 5 and M51–M79 on p. 6.
Both lists retain their numbering. The print edition trims some asides (e.g.
M17, M21), adds some references and omits some live updates. Its PDF SHA-256
is `8c5a1531ebf0f4de8dc1d2eb1e329d169899043a885606c44001ae45f0fa05e0`.
[Zenodo v1.0.3](https://doi.org/10.5281/zenodo.17070518)

- The first post's F07 tooltip clarifies a **month-long interval** can cross
  New Year. A Gregorian named civil month is a separate reading. F21's tooltip
  distinguishes standard units from a machine clock's realization. F23–F24
  introduce the author's CentOS/KVM suspension anecdote. The example below
  models a paused clock. The post supplies no reproducible hypervisor version
  or trace. Its updates point to the sequel, mention sunset day boundaries
  and an Azure leap-year incident, designate the 2017 permalink, and link the
  2025 preprint. [First post][first-archive] · [Azure and Excel source pins][excel]
- The sequel's Reddit update calls out year zero and atomic time (M40 and
  M34/M74). Its introduction anticipates M36. The Corrections section adopts
  “daylight saving time” and links Rohan Jayasekera's two corrections. The
  current list puts the Excel link at M10, as requested, and spells
  “contiguous” in M17. M11 is still the separate claim about a leap-day
  label. The live credits say “69-69” for MetaFilter. The preprint says
  67–69. The actual ordered list supplies positions in both editions.
  [Sequel][more-archive] · [M10 link correction][edit10] · [M17 spelling correction][edit17]

## Reading the ledger

The batch letters identify primary ownership for the proposed checks. C covers
civil calendars, Z named-zone projection, P deployed policy and lookup, H host
clocks and event observations, E duration operations, S time scales and physical
elapsed time, and W wire encodings and display. Each row classifies the claim
within its batch and gives a finite example or a law with an explicit domain.
Nominal Unix ticks and elapsed SI seconds use different coordinates.
A field label, an offset, a zone ID, and a clock reading each carry different
evidence. See the [datetime interoperability contract][contract].

In the Status column, **P** means a planned Lean check, including cases that
can reuse a related landed law. **B** means the row names a directly relevant check or theorem on
the reviewed baseline. **S** means the wording has no checkable universal
claim as written. A pinned specification, downloaded data or a reproduced
external witness is evidence for selecting an input. The ledger adds no Lean
checks. `Synthetic` indicates an authored scenario with no incident asserted.
Unless otherwise indicated, ordinary civil arithmetic is proleptic Gregorian,
week examples use ISO Monday–Sunday, and all instants and offsets in the zone
batch use the nominal Unix coordinate. Start/end label comparisons specify
their two points even when a resulting interval is half-open.

The 113 rows comprise 96 planned, 15 checked on the reviewed baseline,
and 2 scoped entries. Compounds and duplicates keep one row per original number.

## First post

| ID | Batch and classification | Interpretation and Lean property | Witness or scope | Status |
| --- | --- | --- | --- | --- |
| <a id="f01"></a>F01 | Z · compound, civil vs elapsed | (a) Difference of successive local midnight candidates can be 23 or 25 nominal hours. On a no-leap UTC interval this also gives the SI duration. (b) Difference of consecutive UTC midnight instants can be 86401 SI seconds. | New York 2025 spring/fall, [TZ]; 2016-12-31, [leaps] (`Schedule.midnight_succ`, `UnixClock.Tests`). [Units contract][contract] | P |
| <a id="f02"></a>F02 | C · Gregorian counterexample | For a valid month, its interval length is `daysInMonth`. Check February 2023 has 28 labels, below 30. | [Gregorian month law][month] and [RFC 3339 Appendix C][rfc] | P |
| <a id="f03"></a>F03 | C · Gregorian counterexample | Difference between epoch days for January 1 in adjacent years equals 366 for 2024. | 2024 is a Gregorian leap year. [Gregorian API][greg] · [RFC 3339 Appendix C][rfc] | P |
| <a id="f04"></a>F04 | C · Gregorian counterexample | February 29 exists in 2000 and is rejected in 1900. | [Gregorian.Tests][greg-tests], century cases | B |
| <a id="f05"></a>F05 | C · compound, interval boundaries | In a fixed zero-offset/no-leap model, add 86400 s to Sunday 2023-12-31 noon. Monday 2024-01-01 noon has a different date, ISO week and month. | Gregorian and [ISO week projections][iso-week]; no transition required. | P |
| <a id="f06"></a>F06 | C · calendar partition | ISO Monday 2025-03-31 and its Sunday 2025-04-06 share an ISO week and differ in calendar month. | [ISO week projections][iso-week] | P |
| <a id="f07"></a>F07 | C · clarification and literal alternative | (a) The ISO week from 2024-12-30 through 2025-01-05 crosses Gregorian calendar years while keeping one ISO week-year. (b) A month-long interval under a day-preserving month shift, 2024-12-15 to 2025-01-15, crosses January 1. All members of one proleptic Gregorian named month share its year. | Source tooltip and [month membership law][month]. The linked discussion concerns other calendar/year-start policies. [First post][first-archive] | P |
| <a id="f08"></a>F08 | P · deployment configuration | At a fixed instant, a process configured for Asia/Kathmandu sees a +05:45 local offset, different from fixed GMT. Configure the zone explicitly. | `TZ` is process context under [POSIX]; Kathmandu in [TZ]. | P |
| <a id="f09"></a>F09 | P · change of context | A date formatter with stable instant input and contexts UTC then Asia/Kathmandu yields different local readings. | Changing `TZ` is permitted by [POSIX]. A zone's internal rule changes form a separate claim (M01). | P |
| <a id="f10"></a>F10 | P · production qualifier | A production service restarted with a different local zone config renders the same input differently. Check that the observed change does not depend on a test-only flag. | Synthetic production redeploy or travel configuration. A production-specific invariant requires a deployment restriction. [POSIX] | P |
| <a id="f11"></a>F11 | H · accuracy vs presentation | Compare a reading and a reference at the same event in a common coordinate. With error +1 and equal display zones, the wall reading is wrong by one second. | Synthetic, permitted by the system-clock model in [POSIX]. A local display offset alone supplies no accuracy test. | P |
| <a id="f12"></a>F12 | H · undefined error threshold | For each proposed tolerance `B ≥ 0`, choose a representable error `B+1` in an unbounded trace. For a fixed finite word, restrict the claim to errors the carrier can express. | Synthetic settable clock. [POSIX] leaves synchronization unspecified. | P |
| <a id="f13"></a>F13 | H · accuracy over time | If `error(t) = read(t) − ref(t)`, a paused reading across two reference instants has distinct nonzero errors. | First-post paused-guest anecdote, simplified as a trace. [First post][first-archive] | P |
| <a id="f14"></a>F14 | H · distributed agreement | Sample two clocks at the same reference instant and supply errors 0 and +1 s. Their readings differ. | Synthetic host pair under [POSIX]. Same-zone displays are allowed. | P |
| <a id="f15"></a>F15 | H · distributed tolerance | For any finite admissible skew bound `B`, assign representable readings differing by more than `B`. An actual synchronization protocol requires separate error assumptions. | Synthetic; NTP specifies clock offset and delay estimates, [RFC 5905 §8][ntp]. | P |
| <a id="f16"></a>F16 | H · stronger F15 | Two clocks report 1970-01-01 and 2025-01-01 at one reference instant, both representable in signed 64-bit seconds. Their displayed years differ by 55. | Synthetic stale/set clock, no historical outage asserted. [POSIX] · [Unix representation][repr] | P |
| <a id="f17"></a>F17 | H · relative drift | For reference times 0 and 120 s, take server readings 0 and 120 and client readings 1 and 125. The signed skew changes from 1 to 5. | Synthetic rate error, relative version of F13. [RFC 5905 §10][ntp] models clock discipline. | P |
| <a id="f18"></a>F18 | P · distributed configuration | Equal nominal instant counts under UTC and Kathmandu contexts render different wall readings. | Synthetic two-host configuration with the offset pinned by [TZ]; same rule projection as F08. | P |
| <a id="f19"></a>F19 | H · wall-clock range and accuracy | Under a settable wall clock, at reference year 2025 assign a supported old and a supported future value. Test both directions (1970 and 2100 on a sufficiently wide clock). | Synthetic privileged set operations. Define “distant” by threshold or use the explicit dates. [POSIX] | P |
| <a id="f20"></a>F20 | W · representation bounds | The finite-carrier reading has both endpoints. Signed 32-bit Unix seconds admit −2147483648 and +2147483647 while the next positive second overflows. | [UnixRepresentation.Endpoints][endpoints], including 2038-01-19 03:14:07/08. The physical beginning/end of time is outside scope. | B |
| <a id="f21"></a>F21 | H · units vs realized ticks | The SI unit minute is 60 SI seconds. Equal differences of 60 in two clock readings can require different elapsed durations even when both label units seconds. | Synthetic reference clock and suspended guest. [First post][first-archive] · [SI brochure][si] | P |
| <a id="f22"></a>F22 | H · ambiguous tolerance and population | Parametrize “close” by `ε`; a 60-tick interval with a sufficiently long pause exceeds `ε` relative to an ideal 60 s reference. “Most” needs a population and measure. | First-post model; a synthetic ensemble of ideal reference clocks can all disagree with the guest. [First post][first-archive] | P |
| <a id="f23"></a>F23 | H · concrete bound | A trace with 7200 s stopped, then 60 s of unit-rate running at a tick-aligned start, advances by 60 ticks in 7260 s. Assert `7260 > 3600`. | Explicit synthetic replay of the first post's reported two-hour suspension, without a reproduction claim. [First post][first-archive] | P |
| <a id="f24"></a>F24 | H · rhetoric | The reaction has no proposition. Its accompanying clock anecdote is represented by F21–F23. | [First post][first-archive] | S |
| <a id="f25"></a>F25 | W · grid vs physical minimum | One 1 ns tick has positive denotation below one second and fails exact rescaling to whole seconds. | Nanosecond `timespec` field in [POSIX] and [Timestamp.rescale_eq_some_iff][ticks]. No physical minimum is inferred. | P |
| <a id="f26"></a>F26 | W · finer grid | Repeat F25 with target milliseconds. A 1 ns coordinate is positive and smaller than one millisecond. | [POSIX] and [Timestamp.rescale_eq_some_iff][ticks]; shares F25's source value. | P |
| <a id="f27"></a>F27 | H · requirement-dependent | A reproducible date-sensitive test may require application clock output at a specified date different from real now. A fixed injected clock satisfies that requirement. | JDK 21 `Clock.fixed` [Java]; changing the actual host clock is a separate operational choice. | P |
| <a id="f28"></a>F28 | H · production qualifier and alternative | If production's wall clock is ahead and a transition must restore accuracy, an allowed backward set can change its value. If a production replay instead requires historical “now”, a logical clock can supply it without changing the host. | [POSIX] and [Java]. Necessity of an intentionally wrong **host** clock needs a specified deployment contract. | P |
| <a id="f29"></a>F29 | W · missing descriptor | The same bare count interpreted as epoch seconds or milliseconds gives unequal instants. No inference from “common” supplies the unit, origin or kind. | Synthetic `1000` → 1000 s or 1 s, both standard [columnar] descriptor units. | P |
| <a id="f30"></a>F30 | W · format diversity | A tagged integer instant and a complete known-offset text value can denote the same nominal epoch instant while requiring different parsers. | Use UTC-adjusted Parquet payload `0` ms and ISO text `1970-01-01T00:00:00Z`. For a text-to-text control, compare the landed POSIX compact `+0545` with RFC 3339's `+05:45` for the same offset. [columnar] · [iso-text] · [strftime-guide] | P |
| <a id="f31"></a>F31 | W · precision and source spelling | Distinguish grid (ms vs ns) and written precision. Two equivalent fractions `.1` and `.100` denote equal nominal ticks with different written digit counts. | Text fractions and columnar units. [iso-text] · [columnar] | P |
| <a id="f32"></a>F32 | H · event identity vs precision | Timestamp projection from two distinct event IDs at one modeled instant has equal outputs on **any** exact tick grid. Finer ticks also leave observation collisions when the clock is quantized. | Synthetic simultaneous events; for call-level collisions see M76–M77. | P |
| <a id="f33"></a>F33 | H · timestamp role | Model an event with occurrence and record times. A timestamping policy that samples at recording, or uses transaction start, can return a different instant from occurrence. | PostgreSQL 17 `CURRENT_TIMESTAMP` stays fixed at transaction start. [PostgreSQL §9.9.5][postgres] | P |
| <a id="f34"></a>F34 | W · locale grammar ambiguity | Provide two explicit numeric-date orders and the same year pivot. The source's short slash date maps to May 7 and July 5 of 2011. | [CLDR] territory-specific short date patterns (e.g. US and GB); tuple is synthetic input to the two policies. | P |

## Sequel

| ID | Batch and classification | Interpretation and Lean property | Witness or scope | Status |
| --- | --- | --- | --- | --- |
| <a id="m01"></a>M01 | Z · relative offsets | At the same UTC readings before/after the 2025 New York spring cut, compare its offset minus London's. The differences are −5 h and −4 h. | New York changes on March 9 and London on March 30. [TZ] · [Same-instant law][zone] | P |
| <a id="m02"></a>M02 | P · revision and future horizon | For a future query relative to publication, two snapshots for the same zone and instant can disagree. A query beyond supplied coverage must report unavailable unless a separate extrapolation policy is selected. | IANA 2023b gives +02:00 and 2023c gives +03:00 for Beirut at 2023-04-01 00:00 UTC. This is a revision witness rather than a claim about uniform observance. [tz revisions] | P |
| <a id="m03"></a>M03 | P · notice policy | With notice defined as release-to-previously-scheduled-cut time and a policy requiring 7 days, check the changed Beirut prediction missed that threshold. | The 2023b release was about 43 hours before the old cut at March 25 22:00 UTC. Release time is the measured proxy. The post's “plenty” gives no bound or single announcement channel. [tz revisions] | P |
| <a id="m04"></a>M04 | Z · recurring rule vs timestamp | A rule such as second Sunday in March changes the calendar date and instant in successive years, despite a constant scheduled local hour. | New York has March 9 in 2025 and March 8 in 2026 in the pinned data. [TZ] | P |
| <a id="m05"></a>M05 | Z · inter-zone scheduling | Same-year DST start instants differ between two zones. The claim that all zones participate also fails with a fixed-offset zone. | New York and London March 2025, plus Kathmandu. [TZ] | P |
| <a id="m06"></a>M06 | Z · transition magnitude | The offset jump at a DST cut can have absolute magnitude 1800 s. Check both signs if modeling start and end. | The signed-policy regression checks both 1800 s cuts for Lord Howe 2025. [TZ] · [Signed policy regression][dst-tests] | B |
| <a id="m07"></a>M07 | C · calendar-dependent month length | All valid proleptic Gregorian months have 28–31 days. In a Coptic profile, month 13 has 5 ordinary days or 6 leap-year days. Check month-end and its successor on a two-year fixture. | ICU 76.1 Coptic/CE calendar implementation. [Coptic fixture source][icu] | P |
| <a id="m08"></a>M08 | C · calendar cutover | Consecutive day indices in the British 1752 reform profile map to September 2 and September 14. The second label's day differs from both the first plus one and 1. | [Calendar Act][act]. This is a calendar reform, distinct from a zone skipping a local date (M16). | P |
| <a id="m09"></a>M09 | C · simultaneous labels | Project one day index through two calendars and check distinct valid labels with equal day denotation. | Gregorian 1900-03-13 and Julian 1900-02-29 are the landed common-day pair. CLDR Egypt offers Gregorian and Coptic among its preferences for the same territory. [Julian.Tests][julian-tests] · [CLDR] | B |
| <a id="m10"></a>M10 | C · Gregorian counterexample with Julian control | 1900 is divisible by 4 but Gregorian February 29 is invalid. The Julian leap-year rule accepts it. | [Gregorian.Tests][greg-tests] · [Julian.Tests][julian-tests]. The moved source link discusses the Excel compatibility behavior (M11). | B |
| <a id="m11"></a>M11 | C · definition vs software label | By definition a Gregorian common year has no real leap day. Excel's date-1900 profile maps serial 60 to a fictitious leap-day label with no epoch-day image. | The landed regression returns the phantom label at serial 60 and real dates at 59 and 61. [HistoricalLeapYear.Tests][excel-tests] · [Microsoft source pins][excel] | B |
| <a id="m12"></a>M12 | E · ambiguity in duration operation | Adding a fixed 24 SI h needs an instant; adding one local civil day needs calendar, rules and resolution. At noon on March 8 in New York, the two operations yield different March 9 wall hours. A civil target in a gap can have zero candidates. | Pinned 2025 spring cut, [TZ]. On this interval the leap offset is constant, so +86400 nominal s and +86400 SI s agree. “Easy” depends on the operation. | P |
| <a id="m13"></a>M13 | C · calendar and location scope | In fixed proleptic Gregorian chronology, month length is a function of year and month. With calendar or adoption policy varying, the same month name can have different counts. Compare February 1900 under Julian and Gregorian or count 19 realized September 1752 dates under the British reform. | [Julian chronology][julian] · [Calendar Act][act]. Count admitted day labels for the reform reading. | P |
| <a id="m14"></a>M14 | S · unit, granularity and calendar mapping | A seconds-valued coordinate can have fractions and a civil projection. Check −500 ms denotes −1/2 s and projects to the last half-second of 1969 under the repository's signed extension. | [UnixClock.Tests][unix-tests]. POSIX leaves the negative relationship undefined; its nonnegative mapping uses calendar fields. [POSIX] | B |
| <a id="m15"></a>M15 | S · qualified definition vs elapsed time | With POSIX's epoch and nonnegative nominal calendar count this is a definition. Across the 2016 insertion two ordinary UTC labels can be 1 nominal s and 2 elapsed SI s apart. State the origin as 1970-01-01 00:00:00 UTC for nominal time. | [POSIX] fixes 86400 nominal seconds per day; [leaps] supplies the leap and has a bounded step-UTC domain starting in 1972. The physical origin in the Lean axis is TAI. | P |
| <a id="m16"></a>M16 | Z · cyclical weekday vs realized dates | In continuous seven-day arithmetic, Friday precedes Saturday. The local date immediately preceding realized Saturday 2011-12-31 in Apia was Thursday 2011-12-29. The skipped Friday has no wall candidates on the covered cut. | Apia's 2011-12-30 10:00 UTC date-line cut, [TZ]. | P |
| <a id="m17"></a>M17 | Z · adjacency and offset difference | For a specified adjoining-region pair, assume a shared land border and check its two selected offsets differ by 3 h 30. For a date-line crossing, compare neighboring Samoa and American Samoa civil times 24 h apart at the same 2025 instant. | Natural Earth 5.1.2 models the China/Afghanistan border. IANA gives Shanghai/Kabul +08:00/+04:30 and Apia/Pago Pago +13:00/−11:00 at 2025-01-15 00:00 UTC. The geographic relation is input. [Natural Earth][boundaries] · [TZ] | P |
| <a id="m18"></a>M18 | Z · half-hour grid | At one instant Kathmandu and Kolkata differ by 900 s, which is outside the 1800 s grid. | +05:45 and +05:30, [TZ]. | P |
| <a id="m19"></a>M19 | Z · quarter-hour grid | At a supported 1910 instant Paris and UTC differ by 561 s, outside the 900 s grid. | IANA 2025b Paris Mean Time model (pre-1970 tzdb scope), [TZ]. | P |
| <a id="m20"></a>M20 | Z · compound, units vs policy | Whole seconds are the TZif offset grid. In it, a non-DST base offset can still change: Kathmandu offsets on the two sides of the 1985 UTC cut differ by 900 s against fixed zero. Arbitrary mathematical offsets need their own grid. | Both sides of the pinned Kathmandu change are standard time. The two offsets are in [TimeZone.Tests][zone-tests] and [TZ]; synthetic subsecond offsets are supported by the numeric model. | B |
| <a id="m21"></a>M21 | H · consecutive date creation | Suppose each constructor samples a clock. Place the two calls on opposite sides of a tick boundary and check distinct results even with no intervening program action. | Synthetic scheduling trace. JDK `Clock` supplies instants from an explicit clock. [Java] | P |
| <a id="m22"></a>M22 | H · sampling and missed labels | Construct samples one SI second apart whose displayed whole seconds go from target minus one to target plus one after a step. No sample hits the target. Exact equality also needs a grid/phase assumption. | Settable clock [POSIX]; a local gap is an independent way to omit a label (M69). | P |
| <a id="m23"></a>M23 | H · elapsed vs sampled wall time | Let a process start/end `n` reference seconds apart. A wall step of `d` yields an observed wall difference `n+d` and error `abs d`; a pause can yield a smaller difference. | Synthetic clock trace under [POSIX]. Tie “approximately” to a bound; a monotonic counter still needs a rate contract for elapsed SI accuracy. | P |
| <a id="m24"></a>M24 | C · week convention | Under ISO weeks Monday starts the week. Two supplied first-day policies give different week starts for the same Wednesday. | Use the common Monday-based weekday law for the ISO case, then apply the CLDR US Sunday and GB default Monday policies. [WeekDate.weekday_ofEpochDay][day-index-iso] · [CLDR] | P |
| <a id="m25"></a>M25 | C · day boundary convention | In a supplied sunset-boundary profile the day label changes at the sunset parameter. Check that a time between sunset and midnight has a different date under the midnight profile. | Sunset case in the updated first post and its cited [discussion][sunset]. No solar calculation or universal religious convention is assumed. | P |
| <a id="m26"></a>M26 | P · holiday policy | Represent holidays as half-open local intervals. A 19:00–24:00 holiday is five local clock hours, so a rule that insists on whole civil dates is insufficient. | South Australia's Christmas Eve part-day public holiday. [SafeWork SA][holiday] | P |
| <a id="m27"></a>M27 | C · weekend convention | Given a weekday and territory policy, Friday is in one weekend set and outside another. | [CLDR] weekend starts Friday for Egypt and Saturday under the global default. | P |
| <a id="m28"></a>M28 | H · numeric order vs causal order | Numeric timestamp keys can be totally ordered. Two causally related events on different hosts can be timestamped in reverse order by skewed clocks. A causal clock or an explicit ordering guarantee changes the property. | Synthetic send/receive trace; Lamport's 1978 clock condition supplies the contrast and a tie-break design. “Useful” needs an observation such as happens-before preservation. [Lamport][lamport] | P |
| <a id="m29"></a>M29 | Z · daytime zone change | A zone can change its offset inside a local 09:00–17:00 policy window. Check a noon fold on a weekday and a noon gap under a time-of-day-only window. | Brussels, Monday 1918-11-11 at 11:00 UTC, +01:00 → +00:00; Khartoum, Saturday 2000-01-15 at 10:00 UTC, +02:00 → +03:00. [TZ] | P |
| <a id="m30"></a>M30 | H · sleep exactness | The requested delay is 1000 ms. In a normal suspended-then-runnable trace with a 20 ms dispatch delay, the call returns after 1020 ms. | JDK 21 `Thread.sleep` documents timer/scheduler dependence; [POSIX] `nanosleep` names rounding and scheduler delay. [Java] | P |
| <a id="m31"></a>M31 | H · sleep completion contract | A request interrupted after 100 ms may finish exceptionally before 1000 ms. In the separate uninterruptible/no-early-wake model, prove the lower bound from the timer deadline and return condition. | JDK 21 `InterruptedException`; [POSIX] `nanosleep` distinguishes interruption and successful completion. No Java normal-return lower bound is inferred from an exceptional path. [Java] | P |
| <a id="m32"></a>M32 | S · notation vs UTC minute contents | Duration unit minute is 60 SI s. In step UTC the final minute before the 2017 boundary has an extra second label and spans 61 SI s. A negative step can give a 59 s minute in the mathematical schedule. | 2016-12-31 23:59:60.5 in [UnixClock.Tests][unix-tests] and [leaps]. Negative leaps here are hypothetical. | B |
| <a id="m33"></a>M33 | H · timestamp monotonicity | For arbitrary wall observations, a backward set produces a decreasing pair and quantization allows ties. A monotonic API can guarantee nondecrease on its specified domain. | `CLOCK_REALTIME` vs `CLOCK_MONOTONIC`, [POSIX]. See also M36 and M78. | P |
| <a id="m34"></a>M34 | S · ambiguous GMT reference | Fixed GMT+00 and UTC ordinary civil labels can agree by convention. UTC is a leap-aware scale; mean-solar/UT1 readings need Earth-rotation observations and can differ numerically at the same instant. London civil time is a third reading (M35). | IERS Bulletin B 450 gives UT1−UTC = +28.9611 ms at 2025-06-03 00:00 UTC. [TimeScale.Tests][scale-tests] checks the corresponding distinct UT1 reading. The sample does not assign a meaning to unqualified “GMT”. | B |
| <a id="m35"></a>M35 | Z · geographic and seasonal qualifier | A London summer instant projects with +01:00; in winter the offset is zero. Thus “uses GMT” can describe part of the year. | [UK clock changes][uk] · [TZ] London 2025. | P |
| <a id="m36"></a>M36 | H · physical order vs clock order | Reuse M33's step trace with increasing reference instants but decreasing wall readings. Local display can also go backward at a fold. | [POSIX] and [TZ] New York. The claim about physical time itself is outside this clock model. | P |
| <a id="m37"></a>M37 | E · calendar week vs fixed interval | Same-wall noon seven civil days after 2025-03-08 in New York is 167 nominal hours later. Across fall rollback a comparable interval is 169 h. Fixed-duration translation by 604800 s has that difference by construction. | Pinned offset cuts, [TZ]. No leap occurs inside these windows, so the differences also measure elapsed SI time. | P |
| <a id="m38"></a>M38 | E · elapsed vs difference of readings | For the same ideal affine clock of unit rate, endpoint difference is exact. Across the 2016 insertion check the 1 s nominal vs 2 s SI difference from M15; across a reset apply M23's error term. | [leaps]; clock, grid, support, and whether both values are in one coordinate are part of the metric. | P |
| <a id="m39"></a>M39 | W · notation profile | Reject hour 24 with nonzero minutes under an ordinary RFC 3339 clock grammar. Accept 24:12:34 as 87154 s from a GTFS service-day origin in a profile with an extended hour field. | [RFC 3339 §§5.6–5.7][rfc] · [Landed RFC 3339 profile][rfc-guide] · [GTFS] field type Time. Its origin is noon minus 12 h; no generic midnight conversion on offset-change days. | P |
| <a id="m40"></a>M40 | C · theoretical carrier vs numbering scheme | Astronomical proleptic Gregorian admits January 1 for all integer years. A traditional BCE/CE numbering without a year zero uses a different encoding, and bounded APIs can reject negative years and zero. | Year zero in [Gregorian.Tests][greg-tests]; use the [Julian chronology][julian] numbering discussion and [Python] bounds as controls. | P |
| <a id="m41"></a>M41 | W · seconds field after projection | A fixed seconds-level offset can change the displayed second value: adding 561 s to a zero-second label yields second 21. Minute-aligned offsets preserve that component for ordinary seconds. Rounding can also carry into the next second. | Paris Mean Time in the 1910 tzdb profile, [TZ]. RFC 3339 minute offsets alone are insufficient for that exact historical projection. [rfc] | P |
| <a id="m42"></a>M42 | W · year field after projection | A nominal instant at 2025-01-01 00:00 UTC renders as 2024-12-31 in New York. Check the computed year and both valid dates. | [TZ]; fixed −05:00 on the winter segment suffices. | P |
| <a id="m43"></a>M43 | W · bounded calendar/offset assumption | Under one Gregorian calendar and a sub-day offset, the absolute year difference is at most 1. A display of the same day using an era-specific year can have a raw numerical difference ≥ 2. | Gregorian 2020 vs Japanese Reiwa 2, using an explicit era context. [CLDR] era data. The bare comparison across year systems is a comparison of numerals. | P |
| <a id="m44"></a>M44 | W · grammar qualification | A literal four-digit `YYYY` profile has width four by definition. A calendar text profile with expanded years accepts a signed six-digit year such as `+010000-01-01`. Check the overlap and distinct acceptance. | Use the landed POSIX `%F` vectors for 1000, 9999 and rejected 10000 as the fixed-width control. [PosixStrftime.Tests][strftime-tests] · [ECMAScript 2024 expanded years][ecma] · [RFC 3339 §5.6][rfc] | P |
| <a id="m45"></a>M45 | C · valid inputs, invalid merge | Combining April from 2024-04-30 with the day/year of 2023-01-31 yields invalid 2023-04-31. Check both inputs and the rejected output using Gregorian validation. | Authored vector under the [Gregorian API][greg]. | P |
| <a id="m46"></a>M46 | C · stronger M45 | Even with leap years 2024 and 2000, February from 2024-02-29 plus the day/year of 2000-01-31 gives invalid 2000-02-31. | Authored vector under the [Gregorian API][greg]. | P |
| <a id="m47"></a>M47 | E · specification and algebraic domain | W3C XML Schema 1.0 Appendix E defines addition to dateTime with month-end clipping. Check its published order-dependence example (March 30, 2000; +1 day then +1 month vs the reverse). The algorithm computes its specified result; substituting it for a commuting algebra or rolling a UTC leap minute is unjustified. | [XSD] Appendix E explicitly permits different results and excludes leap seconds from the calculations. No defect in the defined algorithm is claimed. | P |
| <a id="m48"></a>M48 | W · runtime-specific range | A Python `datetime.date` profile admits years 1–9999 and rejects −1 and 10001, even though those years exist in an unbounded civil model. | Compare [Python] `MINYEAR` and `MAXYEAR` with the signed packed profile's admitted year −1 and guard at magnitude year 10000. The packed integer carries no text width. [PackedDateTime.Tests][packed-tests] · [Gregorian API][greg] | P |
| <a id="m49"></a>M49 | Z · whole-hour difference | Apply M18's same-time zone pair and test divisibility by 3600 instead of 1800. | 900 s Kathmandu–Kolkata difference, [TZ]. See M57 for a comparison directly to UTC. | P |
| <a id="m50"></a>M50 | W · rounding and information loss | For exact ms→s conversion, a nonzero residue produces precision loss. Two distinct millisecond readings may share one truncated second. Dropping the fraction meets a defined truncation policy. | [UnixRepresentation exact and rounding laws][repr], apply to 1000 and 1001 ms. | P |
| <a id="m51"></a>M51 | W · sub-half qualification | For 499 ms, exact conversion still fails. For −499 ms, floor gives −1 s and nearest gives 0 s. Two positive values below .5 s can collapse to 0 s under rounding. | [UnixRepresentation][repr] supplies exact, floor and truncation; nearest comparison needs an explicit tie/range policy. | P |
| <a id="m52"></a>M52 | W · two-digit year policy | The pivot selects the century. The same text beginning with `69` gives year 1969 at pivot 1969 and 2069 at pivot 1970. With pivot 9900, `99` gives 9999, outside 1900–2099. | Both cases are landed compact-parser vectors. The CPython pin explains the 1969 pivot and Java exposes its own configurable policy. [PackedDateTime.Tests][packed-tests] · [Packed profile][packed] · [Java] | B |
| <a id="m53"></a>M53 | W · prefix ambiguity | With a grammar admitting both basic and extended forms, a shared `2025` prefix cannot commit to the branch before seeing the next symbol. A deterministic parser can buffer and decide with lookahead; this gives no format-independent need for input backtracking. | Compare the next `-` or digit under explicit grammars. The main parser handles a narrower grammar. [iso-text] | P |
| <a id="m54"></a>M54 | W · output commitment | At millisecond precision under nearest rounding, timestamps ending `23:59:59.9994` and `23:59:59.9996` can render on opposite sides of a year boundary. A streaming renderer cannot commit even the first year digit before reading the differing input if the year changes from 1999 to 2000. | Authored trace. Apply rounding before handing broken-down fields to the landed POSIX formatter, or before exact UTC rendering on its grid. [PosixStrftime][strftime-guide] · [UTC text][utc-text] | P |
| <a id="m55"></a>M55 | W · compound, incomplete date and duration grammars | (a) `---12Z` is a valid XSD `gDay` spelling; preserve day and offset without completing it to one instant. (b) The source's duration is lexically admissible with non-normalized fields. Preserve its 178 months separately from its 59 days, 7 h, 30 min, 12.345 s in a nominal normalization; a civil result needs an anchor and policy. | [XSD] §§3.2.6, 3.2.13 and Appendix E. Obligation to implement these types depends on the selected input contract. | P |
| <a id="m56"></a>M56 | Z · counting convention | Count zone IDs, distinct total offsets at an instant, or ideal 15° bands separately. In one release, both the first and second counts exceed 24. | IANA `zone1970.tab` 2025b gives 312 keys. At 2025-01-15 00:00 UTC those keys yield 37 distinct total offsets in the compiled profile. [TZ] | P |
| <a id="m57"></a>M57 | Z · whole-hour absolute offset | A zone's total can be +20700 s from UTC. A fixed +05:45 rule has a checked wall projection, and the Kathmandu transition fixture pins the same value. | [TimeZone.Tests][zone-tests] · [TZ]. M49 compares arbitrary zone pairs. | B |
| <a id="m58"></a>M58 | Z · duplicate with both cuts | Both start and end dates differ in two jurisdictions within 2025. Compare local cut dates as well as the UTC instants from M05. | London March 30 / October 26 and New York March 9 / November 2, [TZ]. | P |
| <a id="m59"></a>M59 | Z · compound sign and magnitude | Separate signed seasonal saving relative to base from the observed cut jump. Lord Howe shows +1800 s on spring onset; under the Irish base policy Dublin's winter saving is −3600 s. | The landed regression checks both signed savings and the 1968 equal-total cut, which shows why a raw TZif DST flag or total offset cannot identify the decomposition. [Signed policy regression][dst-tests] | B |
| <a id="m60"></a>M60 | Z · inverse underdetermination | Even exact simultaneous UTC and local observations only give a total offset. Distinct zone keys can agree now and disagree at other times. Check non-injectivity at 2025-01-15 00:00 UTC and compare the same two zones at 2025-07-15 00:00 UTC. Clock skew adds another unknown. | Denver and Phoenix both use −07:00 at a January 2025 instant. They differ in July when Denver uses −06:00. [TZ] | P |
| <a id="m61"></a>M61 | P · two stack behaviors | Distinguish formatting that applies an explicit zone from parsing or arithmetic that leaves a naive value with no zone. The same fields can lead to different results under the two operations. | Python 3.13 `datetime` naive/aware and `astimezone` contracts. [Python] | P |
| <a id="m62"></a>M62 | P · scope mistaken for fixed offset | In one local deployment, the local schedule can still contain two candidates for one appointment. Show a single site in New York is enough. | Synthetic scheduling deployment over the pinned 2025 fold, [TZ]. A fixed-offset/elapsed-only app would have a different contract. | P |
| <a id="m63"></a>M63 | P · missing policy | In a fold, different allowed occurrence policies produce different instants, even with a capable zone library. Compare `fold=0` vs `fold=1`; the semantic inverse keeps both. | [Python zoneinfo][python-zone] and [TimeZone.Tests][zone-tests]. Zone ID and fold policy are application inputs if the distinction matters. | P |
| <a id="m64"></a>M64 | P · maintenance burden vs semantics | “Easy” is subjective. A static key/offset list cannot reproduce both sides of a changing zone; an older bounded snapshot need not answer a query under a later release. A supplied alias can refer to a missing key. | [TZ], [tz revisions], and [database PR][db-pr]. Correctness depends on the target interval, release and required observations. | P |
| <a id="m65"></a>M65 | S · frame and timebase ambiguity | For an ideal single proper clock the samples lie along one worldline. In a capture→restore trace with a different offset/epoch, equal numerical readings from the logical clock can denote distinct reference instants. Check that the reading/tag pair distinguishes the two cases. In a two-rate physical model elapsed proper durations depend on the worldlines. | Synthetic metadata/rate traces; [NIST relativity experiment][nist] illustrates two physical rates, not a change of reference frame inferred from a label. | P |
| <a id="m66"></a>M66 | C · extrapolating a successful test | A replace-year expiry function succeeds on 2012-02-28, fails on 2012-02-29 and succeeds on March 1. | The landed Azure fixture checks the 2012-02-29 → invalid 2013-02-29 candidate and both adjacent dates. [HistoricalLeapYear.Tests][excel-tests] · [Microsoft incident pin][excel] | B |
| <a id="m67"></a>M67 | C · year length depends on chronology | A proleptic Gregorian year has 365 or 366 labels. In the British reform profile, 1752 has 355 realized days: 366 minus the 11 omitted labels. | [Calendar Act][act]. Compute the day-index distance between the two successive legal New Years. | P |
| <a id="m68"></a>M68 | C · duplicate and alternative | Strict increment holds for a contiguous day **index**. It can fail for calendar **labels**: check the adjacent-day pair from M08; M16 gives a distinct zone-induced skip. | [Calendar Act][act] and [TZ]. Reuse the M08 fixture without re-proving it. | P |
| <a id="m69"></a>M69 | Z · compound underdetermination | A date alone can denote an interval; a time-of-day alone lacks a day. A full local datetime can have zero candidates in a gap or at least two in a fold. A complete known-offset reading of an ordinary second with a fixed nominal profile is unique there. | [TimeZone.Tests][zone-tests] includes zero and two candidates with a known support. [UnixInterop][interop] treats the distinct physical-clock inverse; [iso-text] gives ordinary offset semantics. | P |
| <a id="m70"></a>M70 | C · repeats M10 | Four-year periodicity fails at Gregorian common centuries. Compare the non-leap 1900 with leap 2000. The 100-year separation is divisible by 4, so a globally period-4 predicate cannot distinguish them. | [Gregorian.Tests][greg-tests]; the Julian control satisfies the divisible-by-four rule. [Julian chronology][julian] | B |
| <a id="m71"></a>M71 | P · geography lookup | A state-only function cannot return both correct offsets for two localities in one state at the same instant. A legal region boundary may require finer location evidence. | Miami and Pensacola have different offsets under Florida's Eastern/Central split in 49 CFR §71.5 and corresponding IANA coverage notes. [US boundary rule][cfr] · [TZ] | P |
| <a id="m72"></a>M72 | P · key ambiguity and narrower alternative | A city-name string cannot select a unique zone if two jurisdictions share that name. Use Portland, Maine and Portland, Oregon at one reference instant. A fully identified locality may suffice for a particular dated lookup dataset. | Name collision with Eastern and Pacific civil rules. [Maine city][portland-me] · [Oregon city][portland-or] · [TZ] | P |
| <a id="m73"></a>M73 | S · proper vs coordinate time | Given two ideal clocks with positive rates `1` and `1+ε` for the same coordinate interval (where `ε>0`), their accumulated proper times differ. Inferring actual rates requires a physical model and observations. | Chou et al. detected a frequency shift across a 33 cm elevation difference. The laboratory result witnesses the rate effect at small height separation. [NIST publication][nist] · [NIST experiment summary][nist-news] | P |
| <a id="m74"></a>M74 | S · units vs time-system readings | A fixed SI hour is 3600 SI seconds. Compare the UTC civil hour spanning the 2016 insertion (3601 SI s) with the next UTC civil hour (3600 SI s). A uniform nominal clock keeps equal nominal hour differences. | [leaps]. M73 models another reason that equal coordinate increments need not represent equal proper durations. | P |
| <a id="m75"></a>M75 | S · schedule knowledge vs prediction | Querying a published schedule within coverage is computable. Two extensions that agree on the supplied history but differ at a future cut show that history alone cannot determine the next leap. | [leaps], including Bulletin C 52 and the horizon/decision of C 72. Use the [versioned history][leap-guide] for published queries. The two extensions are hypothetical. | P |
| <a id="m76"></a>M76 | H · representation vs effective resolution | An integer-nanosecond return type can emit only multiples of 1000000 ns in a millisecond-quantized model. Check the output grid separately from its type and observed accuracy. | JDK `Clock.tickMillis` and `Clock.millis`, [Java]; [POSIX] exposes a separate resolution query. | P |
| <a id="m77"></a>M77 | H · duplicate readings | Two distinct sample instants inside one quantization bin return equal values. | Synthetic 1 ns and 2 ns instants under a 1 ms resolution model; [Java] tick clock. See F32 for distinct events sharing a timestamp. | P |
| <a id="m78"></a>M78 | H · stronger ordering than M77 or M33 | M77's tie alone refutes strict increase; a permitted wall step yields a decrease. Nondecrease under a stated monotonic API also allows ties. | [POSIX] clock contracts and M33's stepped trace. | P |
| <a id="m79"></a>M79 | S · deployment speculation | The wording predicts where unspecified software will run. No universal deployment claim is testable. A toy distinct-rate counterexample to assuming common elapsed time belongs to M73; strong-field physics or a flight artifact would require separate assumptions and evidence. | Post's black-hole aside and cited commentary. [Sequel][more-archive] | S |

## Evidence for implementation

Use a frozen source or specified profile for every external fixture. These are
the inputs to the demonstration. A kernel-checked fixture establishes the
result for the values supplied to Lean. Correspondence to a law, release or
measurement depends on transcription and the cited source.

| Evidence | Reproduction and limits |
| --- | --- |
| Zone offsets, DST and realized local dates | Verify IANA [tzdata 2025b][tz] SHA-256 `11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474`. Compile the named source files using `zic`, then use `TZDIR=… zdump -V -c <first-year>,<exclusive-year> <zone>` for cuts. For M56 use every key in `zone1970.tab` and deduplicate `utcoffset()` at the same UTC instant against the compiled tree. The ledger's counts used glibc `zic` 2.41. Carry before/after totals and the half-open support used for each inverse. Pre-1970 cases refer to the selected release's historical model. [Existing zone reproduction][zone-doc] |
| Signed saving and zone revisions | [IANA 2026a][tz-2026a] SHA-256 `77b541725937bb53bd92bd484c0b43bec8545e2d3431ee01f04ef8f2203ba2b7` gives Dublin/Lord Howe source rows, with fixture hashes and `zic` recipe in the [daylight saving guide][dst-guide]. For Lebanon, compare [2023b][tz revisions] SHA-256 `9b78fd264f95611fe987a95721456cd5aac9f55e6915be4a9ca2997bc7ce0e6c` and [2023c][tz-2023c] SHA-256 `3f510b5d1b4ae9bb38e485aa302a776b317fb3637bdb6404c4adf7b6cadd965c`, `NEWS` and `Asia/Beirut` with identical query endpoints. IANA source base/saving and a TZif raw daylight flag are different observations. |
| Leap and scientific data | [Main's support and digests][leaps] pin the leap table through Bulletin C 72 and its exclusive expiry. [Bulletin C 52][iers52] announces the 2016 insertion, SHA-256 `e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0`. The landed [time-scales guide][scales-guide] identifies the BIPM, GPS and IERS Bulletin B/D sources and Circular T samples. Use a dimensioned rate input for M65/M73 and retain the observational limits of [Chou et al., 2010][nist]. |
| Calendar and locale | [Calendar (New Style) Act 1750 §1][act] specifies the cutover and year-start change. Its retrieved HTML SHA-256 is `ebe6c947f104c4c72fe67809698d7b14e2967ffcc33c7cd52176e011b78dc5b6`. Read this as a legal label change for its scope. [ICU 76.1 CE calendar source][icu] (SHA-256 `f21c4e43b583d63dd2575111b11397fb00a33d1789970cefbb83b2926dd7a2fe`) gives the 13-month index formula. [CLDR 46][cldr] provides week/weekend, calendar preference and era data (SHA-256 `ba69293f856d02807ee33ec1bad067991c2289f188f67c96ab1d5f25dc96c16d`), with date patterns in the same release's main locale data. |
| Clock APIs and deployments | [POSIX.1-2024][posix] §4.19 defines the epoch coordinate. Its [clock][posix-clock], [time zone][posix-tz] and [sleep][posix-sleep] functions document settable vs monotonic clocks, resolution, `TZ` and interruption. [Java SE 21][java] supplies fixed and tick clocks, [interruption and timer behavior][java-thread] and a [year-pivot setter][java-pivot]. [RFC 5905][ntp] supplies synchronization observations. For modeling use supplied traces. Historic guest behavior stays attributed to the post. |
| Wire profiles | [RFC 3339 (July 2002)][rfc] plain-text SHA-256 `9ab2b8864a85dca73a88f49b0927bc7bc85f596926e4fd1890905777924e700a`; [W3C XML Schema 1.0 Part 2, Second Edition][xsd] dated HTML SHA-256 `980de872aa2c50013d5202176eb85eef3f183a7df635fdcb6b4aa34c1c12eb72`. [GTFS reference at 9e5344c][gtfs] file SHA-256 `a678839bcf0b34f529831024450a7934a09e980c5c89d4511da98d75d31ceec0`. [ECMAScript 2024][ecma], [Python 3.13.0][python] and the [packed profile source pins][packed] scope the range and spelling examples. |

## Repository baseline and batch boundaries

Reviewed main at [`50d4cc5a50ca7d582e109700d35016dd6e9a67c7`][main].
[The datetime architecture][contract] landed in [#5527][architecture-pr].
The calendar and practical reuse plan below names the landed APIs. The
practical track also includes Unix integer, civil and Binary64 conversions
and clock profiles. The wire track includes ISO basic and
extended date text, [HTTP and mail dates][internet-guide], [CBOR temporal
tags][cbor-guide], [MessagePack timestamps][msgpack-guide], RFC 3339,
Arrow/Parquet dates and timestamps, Parquet INT96, and bounded TZif. [#5543][astronomy-pr] provides adjacent
Science-region astronomy contracts.

| Work | State at baseline and boundary |
| --- | --- |
| [#5536 time scales][scales-pr] | On main. `Numeric.TimeScale` adds exact affine TAI ↔ conventional GPS and TT(TAI) maps, a source-labelled UTC window over `UnixClock.Schedule`, and independently supported corrections for GPS system time, TT(BIPM), UT1/DUT1 and UTC(k). GPS zero is 1980-01-06 00:00:00 UTC. UT1 and laboratory values take observations as input. Historical ET and barycentric conversions are separate. [Guide][scales-guide] |
| [#5548 signed saving][dst-pr] | On main. `Numeric.TimeZone.Policy` keeps signed base/saving and equal-total cuts, then projects to `NamedZone`. `Formats.TZif.LocalTypes` exposes the bounded raw type. The landed regression pins Dublin and Lord Howe. [Guide][dst-guide] |
| [#5528 partial zone queries][db-pr] | On main. `Numeric.TimeZone.Database` consumes supplied named zones and aliases. It retains all fold candidates and traces actual reads, with distinct unknown-key, missing-target, cycle and hop-limit errors. Its agreement laws apply on recorded reads under stated hypotheses. [Guide][db-guide] |
| [#5534 bounded TZif ingestion][tzif-pr] | On main. `Formats.TZif.Database` yields named zones and direct `Link` aliases from supplied leap-free v2/v3 bytes on the admitted interval. The final explicit transition caps support; the footer is opaque and unspecified local types fail admission. The guide documents the constructor seam to the Numeric database. [Guide][tzif-guide] |
| [#5540 leap histories][leap-pr] and [#5538 RFC 3339][rfc-pr] | On main. The leap profile adds versioned IERS histories and smooth smears. RFC 3339 parses offset evidence including `-00:00` and applies a supplied leap policy. Its ordinary civil projection has a separate domain. [Leap guide][leap-guide] · [RFC 3339 guide][rfc-guide] |
| [#5562 datetime institution][logic-datetime-pr] and [#5553 scalar projections][datetime-interop-pr] | On main. The former parameterizes typed zone observations and proves satisfaction under signature inclusion. The latter supplies exact nominal TIMESTAMP and DATE projections for supported formats. [Logic.Datetime.Thms][logic-datetime] · [Formats.DatetimeInterop.Thms][interop-formats] |
| [#5546 duration profiles][duration-pr], [#5550 Ion][ion-pr] and [#5547 GNSS][gnss-pr] | Open. The duration PR distinguishes fixed, calendar-relative and measured values; its Parquet adapter measures nominal UTC-adjusted ticks. Ion and GNSS own their wire and scientific profiles respectively. Later batches can use the landed APIs when applicable. |

### Direct reuse from main

| Landed work | Reuse and boundary |
| --- | --- |
| [#5531 Julian chronology and common weekday][julian-pr] | Use [Julian.Thms][julian-thms] for the common day-index conversions and leap-rule control (M09/M10/M13/M70). Use [DayIndex.ISOWeek.Thms][day-index-iso] to identify ISO week weekdays with `DayIndex.weekday` (F05–F07/M24). The British cutover checks (M08/M68) use both proleptic projections and a separate, Act-sourced switch. |
| [#5537 Excel/Azure compatibility][excel-pr] | Cite [HistoricalLeapYear.Tests][excel-tests] for the checked Excel serial-60 and Azure expiry examples (M11/M66). Use [HistoricalLeapYear.Thms][excel-thms] if a new result composes either profile. Preserve the distinction between the Excel label and its absent epoch-day image, and between the Azure candidate and its rejection. |
| [#5529 compact and signed packed dates][packed-pr] | Use [PackedDateTime.Thms][packed-thms] and its checked vectors for pivot choice (M52) and the bounded Gregorian integer range (M48). The inverse for compact text uses the same pivot in both directions. The packed integer law concerns an integer code, with no spelling or zone evidence. |
| [#5532 POSIX strftime][strftime-pr] | Use [PosixStrftime.Thms][strftime-thms] and its glibc/Lean vectors for the text profile contrast (F30), the supported `%F` year domain (M44), and rendering prepared fields (M54). The covered C-locale cases include compact offset output, and `format_utc` agrees with the nominal whole-second UTC writer. Locale-specific date parsing (F34) and rounding (M54) need their own models. [POSIX profile and source pins][strftime-guide] |

### Proposed Lean PRs

Each table row above has one primary batch. Cross-references reuse a fixture
or an idea rather than making another batch's module an import. A B row
can keep its existing reference. Cite ledger IDs in each PR and consolidate
checked references in a later ledger edit so the batch diffs stay disjoint.
Suggested paths below are test entry points;
the listed imports are the proposed direct prerequisites from main, with the `Silmaril.` prefix omitted.
External evidence is fixture data, never a build-time network dependency.

| PR | Proposed path | Direct dependencies and evidence |
| --- | --- | --- |
| C · Calendar labels and cutovers | `tests/numeric/datetime-falsehoods/Calendar.lean` | `Numeric.Gregorian.Month.Thms`, `Numeric.Gregorian.ISODate.Thms`, `Numeric.Julian.Thms`, and `Numeric.DayIndex.ISOWeek.Thms`. Use finite British/Coptic and locale fixtures from the Act, ICU and CLDR. Link the landed Gregorian, Julian, Excel and Azure checks for B rows. |
| Z · Named-zone relations | `tests/numeric/datetime-falsehoods/Zone.lean` | `Numeric.TimeZone.Thms` for candidates, folds/gaps and comparisons. Transcribe bounded IANA total-offset rows and cite the landed signed-policy checks for M06/M59. No database, TZif decoder or political extrapolator is required. |
| P · Deployed zone policy and lookup | `tests/numeric/datetime-falsehoods/Policy.lean` | `Numeric.TimeZone.Thms` for explicit contexts and `Numeric.TimeZone.Database.Thms` for M02/M64 snapshot and alias queries. Use finite inputs for releases, location-to-key and holiday policy. Draw inputs from IANA releases, POSIX `TZ`, the US boundary rule and SafeWork SA; report missing inputs explicitly. Use supplied named zones; the TZif adapter is unnecessary for these lookup properties. |
| H · Host observations and event order | `tests/numeric/datetime-falsehoods/Clock.lean` | Lean core only. Use finite integer clock/event traces, with representability thresholds as hypotheses when needed. POSIX, Java, PostgreSQL and Lamport supply API/ordering semantics. No system time writes or live sleep tests. |
| E · Duration and interval operations | `tests/numeric/datetime-falsehoods/Duration.lean` | `Numeric.TimeZone.Thms` and `Numeric.UnixClock.Thms`. Use one bounded zone interval and one leap window. Model Appendix E's small day/month example with existing Gregorian definitions and an explicit clipping rule. The landed clock/zone APIs and published inputs suffice while #5546 is open. |
| S · Time coordinates and physical scales | `tests/numeric/datetime-falsehoods/TimeScale.lean` | `Numeric.UnixClock.Thms` for elapsed/nominal maps and `Numeric.LeapAdjustment.Thms` for M75's published coverage. Link the landed M34 scale fixture. Use small rational-rate traces for M65/M73 with IERS, BIPM and NIST as context. |
| W · Text, display and storage | `tests/formats/datetime-falsehoods/Wire.lean` | `Formats.ISO8601.Thms`, `Formats.PosixStrftime.Thms` (re-exports the exact UTC text laws), `Formats.RFC3339.Thms`, `Formats.PackedDateTime.Thms`, `Formats.ColumnarTimestamp.Thms`, `Numeric.UnixRepresentation.Thms`, `Numeric.Timestamp.Thms` for the direct exact-rescale law, and `Formats.DatetimeInterop.Thms` for the adjusted Parquet scalar seam. Reuse the landed POSIX rendering and compact/packed APIs on their covered domains. Use small profile inputs from RFC 3339, GTFS, XML Schema and ECMAScript. Check the landed F20 via its existing endpoint module. No open codec PR is required. |

### Named statements and base headers

These are proposed declaration names. Keep fixture-specific statements in the
batch's Lean entry point. The base headers below supply the reusable laws.
The bridge may use those headers directly.

| Batch | Proposed statement | Base for the proof |
| --- | --- | --- |
| C | `britishCutover_succ_skipsLabels` (M08/M68). For the Act-sourced profile, decode a shared day index and its successor as 1752-09-02 Julian and 1752-09-14 Gregorian. | [Julian.Thms][julian-thms], [Gregorian.Thms][greg-thms] and the stated cutover. |
| Z | `newYorkFold_hasTwoCandidates` (M69). In the pinned 2025 support, 01:00 local November 2 has exactly the two nominal preimages 05:00 and 06:00 UTC. | [TimeZone.Thms][zone], especially `Rules.mem_candidates_iff`; the [landed zone fixture][zone-tests] already checks this pair. |
| P | `beirutSnapshots_toLocal_ne` (M02). The same `.toLocal` query at 2023-04-01 00:00 UTC succeeds against both bounded releases and returns wall readings one hour apart. | [TimeZone.Database.Thms][db-thms] and each release's transcribed `NamedZone` rows. |
| H | `backwardWallStep_decreasesReading` (M33/M36/M78). In the step trace, reference instants increase from 0 to 1 s while readings go from 0 to −1 s. | Lean core and the supplied trace, in `tests/numeric/datetime-falsehoods/Clock.lean`. |
| E | `newYorkSpringCivilWeek_elapsed` (M37). Two Saturdays at local noon, March 8 and 15, 2025, are 167 nominal hours apart. The elapsed SI difference agrees because the leap offset is equal at the endpoints. | [TimeZone.Thms][zone] and [UnixClock.Thms][unix-thms], using `Schedule.tai_sub_sharp`. |
| S | `utcLeapHour_elapsed_ne_next` (M74). The final UTC hour of 2016 spans 3601 SI seconds, and the first UTC hour of 2017 spans 3600. Measure the differences on the supported physical axis. | [UnixClock.Thms][unix-thms] and the [IERS fixture][unix-tests]. |
| W | `offsetTextToParquet_eq_ok_iff` (F30/M50). Given successful parsing of a known-offset text, encoding into a fixed UTC-adjusted Parquet unit yields a given signed payload exactly when the parsed and decoded nominal nanosecond counts agree. | [ISO8601.Thms][iso-thms] and [Formats.DatetimeInterop.Thms][interop-formats], whose `encode_eq_ok_iff` is the shared adjusted Parquet law. The [landed scalar example][offset-example] checks the known-offset composition using [ColumnarTimestamp.Thms][columnar-thms]. |

### Optional downstream Institution example

Use `examples/datetime-falsehoods/Institution.lean` as a leaf with direct
imports of `Silmaril.Logic.Datetime.Thms` and `Silmaril.Numeric.TimeZone.Thms`.
The first slice can use the landed rule APIs and a bounded fixture directly,
independently of the seven follow-up PRs. The other batches retain their
existing region dependencies.
[Datetime institution boundary][institution-boundary] · [Logic.Datetime.Thms][logic-datetime]

For M69, adapt a checked `TimeZone.Rules` to `Logic.Datetime.ZoneSemantics`.
Use nominal instant ticks and wall ticks as the coordinates. Define `localAt`
from the partial rule projection, with instant coverage from its support.
Propose `zoneSemantics_candidates_eq` to identify the institution's candidate
set with membership in `Rules.candidates`, using `Rules.mem_candidates_iff`.
Set `localComplete` only where the adapter can justify that the supplied
rules cover the full reference fiber.

Name the first exercise `newYorkFold_satisfiesCandidatesEq`. The installed
New York zone satisfies the two-candidate observation from the Z row above.
With completeness at that reading, both instants may resolve and neither
singleton satisfies `MustResolve`. Reuse `Logic.Datetime.satisfaction` for
the two-way law under an inclusion that keeps the New York key. Reflection
of entailment for an entire room would require a separate model-expansion
argument. The wire batch's scalar denotation law remains available for a
later display or storage example.
[Landed zone fixture][zone-tests] · [Room and Corridor][room]

The proposed files are leaf checks. If a later batch generalizes them into a
library contribution, pure semantics use `Silmaril/Numeric/<Topic>/Defs.lean`
and `Thms.lean`. Admission, text and wire schemas use the analogous
`Silmaril/Formats/<Topic>/` paths, with Formats importing Numeric as needed.
Use `module` and public API imports. Keep longer proofs in
`Silmaril/Proofs/<Region>/<Topic>/`, imported privately by the theorem header;
import only public headers from other topics. These batches require no
region-map change. [Region map][regions] · [Contribution rules][agents]

For a future batch, build its exact imported targets with `lake build --wfail`
and run `lake env lean -DwarningAsError=true <test-path>` for its leaf. Review
the applicable `make check` targets and inspect the axioms of any new exported
theorem. Record checked status with the exact declaration or fixture link,
commit, command, result and domain. Existing B entries identify baseline code;
they do not record a fresh build in this inventory.

[first]: https://infiniteundo.com/post/25326999628/falsehoods-programmers-believe-about-time
[more]: https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time
[first-archive]: https://web.archive.org/web/20261116233710id_/https://infiniteundo.com/post/25326999628/falsehoods-programmers-believe-about-time
[more-archive]: https://web.archive.org/web/20261116233739id_/https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time
[edit10]: https://x.com/RohanSJ/status/216936268217597952
[edit17]: https://x.com/RohanSJ/status/216937608138342400
[sunset]: https://news.ycombinator.com/item?id=4130904
[main]: https://github.com/hiloopai/silmaril-lean/tree/50d4cc5a50ca7d582e109700d35016dd6e9a67c7
[contract]: datetime-architecture.md
[institution-boundary]: datetime-architecture.md#institution-boundary
[room]: ../../../Silmaril/Logic/Institution/Room.lean
[logic-datetime]: ../../../Silmaril/Logic/Datetime/Thms.lean
[logic-datetime-pr]: https://github.com/hiloopai/silmaril-lean/pull/5562
[interop-formats]: ../../../Silmaril/Formats/DatetimeInterop/Thms.lean
[datetime-interop-pr]: https://github.com/hiloopai/silmaril-lean/pull/5553
[agents]: ../../../AGENTS.md
[regions]: ../../../regions.toml
[greg]: ../../../Silmaril/Numeric/Gregorian/Defs.lean
[greg-thms]: ../../../Silmaril/Numeric/Gregorian/Thms.lean
[greg-tests]: ../../../Silmaril/Numeric/Gregorian/Tests.lean
[month]: ../../../Silmaril/Numeric/Gregorian/Month/Thms.lean
[iso-week]: ../../../Silmaril/Numeric/Gregorian/ISODate/Thms.lean
[julian]: julian-chronology.md
[julian-tests]: ../../../Silmaril/Numeric/Julian/Tests.lean
[julian-thms]: ../../../Silmaril/Numeric/Julian/Thms.lean
[day-index-iso]: ../../../Silmaril/Numeric/DayIndex/ISOWeek/Thms.lean
[excel]: historical-leap-year.md
[excel-thms]: ../../../Silmaril/Numeric/HistoricalLeapYear/Thms.lean
[excel-tests]: ../../../Silmaril/Numeric/HistoricalLeapYear/Tests.lean
[leaps]: unix-clock.md#signed-leap-schedule-and-published-support
[unix-tests]: ../../../Silmaril/Numeric/UnixClock/Tests.lean
[unix-thms]: ../../../Silmaril/Numeric/UnixClock/Thms.lean
[zone]: ../../../Silmaril/Numeric/TimeZone/Thms.lean
[zone-tests]: ../../../Silmaril/Numeric/TimeZone/Tests.lean
[zone-doc]: time-zone-rules.md
[interop]: ../../../Silmaril/Numeric/UnixInterop/Thms.lean
[ticks]: ../../../Silmaril/Numeric/Timestamp/Thms.lean
[repr]: ../../../Silmaril/Numeric/UnixRepresentation/Thms.lean
[endpoints]: ../../../Silmaril/Numeric/UnixRepresentation/Endpoints.lean
[packed]: packed-datetime.md
[packed-thms]: ../../../Silmaril/Formats/PackedDateTime/Thms.lean
[packed-tests]: ../../../Silmaril/Formats/PackedDateTime/Tests.lean
[iso-text]: iso8601-calendar-profile.md
[iso-thms]: ../../../Silmaril/Formats/ISO8601/Thms.lean
[utc-text]: ../../../Silmaril/Formats/ISO8601/UTCText/Thms.lean
[columnar]: ../databases/columnar-timestamp.md
[columnar-thms]: ../../../Silmaril/Formats/ColumnarTimestamp/Thms.lean
[offset-example]: ../../../Silmaril/Formats/Parquet/Timestamp/Examples.lean
[architecture-pr]: https://github.com/hiloopai/silmaril-lean/pull/5527
[julian-pr]: https://github.com/hiloopai/silmaril-lean/pull/5531
[excel-pr]: https://github.com/hiloopai/silmaril-lean/pull/5537
[packed-pr]: https://github.com/hiloopai/silmaril-lean/pull/5529
[strftime-pr]: https://github.com/hiloopai/silmaril-lean/pull/5532
[strftime-thms]: ../../../Silmaril/Formats/PosixStrftime/Thms.lean
[strftime-tests]: ../../../Silmaril/Formats/PosixStrftime/Tests.lean
[scales-pr]: https://github.com/hiloopai/silmaril-lean/pull/5536
[scales-guide]: time-scales.md
[scale-tests]: ../../../Silmaril/Numeric/TimeScale/Tests.lean
[dst-pr]: https://github.com/hiloopai/silmaril-lean/pull/5548
[dst-guide]: daylight-saving.md
[dst-tests]: ../../../tests/numeric/daylight-saving/Regression.lean
[db-pr]: https://github.com/hiloopai/silmaril-lean/pull/5528
[db-guide]: time-zone-database.md
[db-thms]: ../../../Silmaril/Numeric/TimeZone/Database/Thms.lean
[tzif-pr]: https://github.com/hiloopai/silmaril-lean/pull/5534
[tzif-guide]: tzif-database.md
[leap-pr]: https://github.com/hiloopai/silmaril-lean/pull/5540
[duration-pr]: https://github.com/hiloopai/silmaril-lean/pull/5546
[rfc-pr]: https://github.com/hiloopai/silmaril-lean/pull/5538
[msgpack-guide]: messagepack-timestamp.md
[leap-guide]: leap-adjustments.md
[rfc-guide]: rfc3339.md
[strftime-guide]: posix-strftime.md
[internet-guide]: http-mail-dates.md
[cbor-guide]: ../formats/cbor-temporal-tags.md
[ion-pr]: https://github.com/hiloopai/silmaril-lean/pull/5550
[astronomy-pr]: https://github.com/hiloopai/silmaril-lean/pull/5543
[gnss-pr]: https://github.com/hiloopai/silmaril-lean/pull/5547
[tz]: https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
[tz-2026a]: https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz
[tz revisions]: https://data.iana.org/time-zones/releases/tzdata2023b.tar.gz
[tz-2023c]: https://data.iana.org/time-zones/releases/tzdata2023c.tar.gz
[iers52]: https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52
[act]: https://www.legislation.gov.uk/apgb/Geo2/24/23/section/1.
[icu]: https://github.com/unicode-org/icu/blob/release-76-1/icu4c/source/i18n/cecal.cpp
[cldr]: https://github.com/unicode-org/cldr/blob/release-46/common/supplemental/supplementalData.xml
[holiday]: https://www.safework.sa.gov.au/resources/public-holidays
[boundaries]: https://github.com/nvkelso/natural-earth-vector/blob/v5.1.2/geojson/ne_10m_admin_0_countries.geojson
[portland-me]: https://www.portlandmaine.gov/
[portland-or]: https://www.portland.gov/
[cfr]: https://www.govinfo.gov/content/pkg/CFR-2025-title49-vol1/pdf/CFR-2025-title49-vol1-sec71-5.pdf
[uk]: https://www.gov.uk/when-do-the-clocks-change
[posix]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19
[posix-clock]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/clock_getres.html
[posix-tz]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/tzset.html
[posix-sleep]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/nanosleep.html
[java]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/time/Clock.html
[java-thread]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/Thread.html#sleep(long)
[java-pivot]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/text/SimpleDateFormat.html#set2DigitYearStart(java.util.Date)
[ntp]: https://www.rfc-editor.org/rfc/rfc5905.html
[lamport]: https://lamport.azurewebsites.net/pubs/time-clocks.pdf
[postgres]: https://www.postgresql.org/docs/17/functions-datetime.html#FUNCTIONS-DATETIME-CURRENT
[python]: https://docs.python.org/release/3.13.0/library/datetime.html
[python-zone]: https://docs.python.org/release/3.13.0/library/zoneinfo.html
[rfc]: https://www.rfc-editor.org/rfc/rfc3339.html
[xsd]: https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/
[gtfs]: https://github.com/google/transit/blob/9e5344c220525ede6815d941ce0f14d64810fb7d/gtfs/spec/en/reference.md#field-types
[ecma]: https://262.ecma-international.org/15.0/index.html#sec-expanded-years
[nist]: https://www.nist.gov/publications/relativity-and-optical-clocks
[nist-news]: https://www.nist.gov/news-events/news/2010/09/nist-pair-aluminum-atomic-clocks-reveal-einsteins-relativity-personal-scale
[si]: https://www.bipm.org/en/publications/si-brochure
