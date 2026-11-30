# Batch H · Host clocks and event observations

[Clock.lean](Clock.lean) uses Lean core and pure integer traces. Reference and
clock readings use the same coordinate in each comparison. Accuracy concerns
agreement with that reference, elapsed accuracy concerns differences, and
nondecrease permits equal readings. An order embedding preserves and reflects
strict reference order. Event identity and preservation of happens-before use
separate contracts, since simultaneous events, host skew, and recording policy
affect those observations independently.

The inventory is pinned at [PR #5569, commit 7fbac3b][inventory]. The row IDs index
the original 2012-06-18 and 2012-06-20 ordered lists, captured on 2026-11-16
at 23:37:10 and 23:37:39 UTC. The capture hashes are recorded in the inventory.
The numbering matches preprint v1.0.3, pp. 2–3 and 4–6. [First post][first]
· [Sequel][sequel] · [Preprint][preprint]

Batch H has 26 planned rows, one scoped row, and zero baseline-status
rows. The table names declarations in `DatetimeFalsehoods.Clock` in
[Clock.lean](Clock.lean). Every checked negative applies to the predicate in
the corresponding positive case, or to the explicitly indicated specialization.

| ID | Inventory | Kind | Ideal or literal check | Witness or scope check | Scope |
| --- | --- | --- | --- | --- | --- |
| F11 | P | Refutation | `agreeWithin_of_equal`, `within_same_display_offset` | `one_second_error`, `one_second_clock_disagrees` | A common display offset cancels. Synthetic +1 second error at a shared reference instant. |
| F12 | P | Parametric refutation | `agreeWithin_of_equal` | `offset_exceeds_bound`, `skew_exceeds_bound_in_range`, `in_range_skew_bound` | Any nonnegative integer tolerance `B`, synthetic offset `B + 1`. A bounded carrier needs headroom and has a maximum possible skew. |
| F13 | P | Refutation | `stableSkew_offsets` | `paused_error_changes` | Origin-shifted unit-rate clocks keep constant error. The synthetic guest reads zero at reference seconds 1 and 2, with errors −1 and −2. |
| F14 | P | Refutation | `agreeWithin_of_equal`, `within_same_display_offset` | `one_second_clock_disagrees` | Compare synthetic host clocks at one instant in a common coordinate. Exact agreement is zero tolerance. |
| F15 | P | Parametric refutation | `agreeWithin_of_equal` | `offset_exceeds_bound`, `skew_exceeds_bound_in_range`, `in_range_skew_bound` | Same tolerance law as F12, with another host as comparator. Bounds from a synchronization protocol require its operating assumptions. |
| F16 | P | Dated refutation | `agreeWithin_of_equal` | `january1_samples`, `decades_of_skew` | Two synthetic reports at one event carry UTC year labels 1970 and 2025. Both second counts fit a signed 64-bit carrier. |
| F17 | P | Refutation | `stableSkew_offsets` | `client_skew_changes` | Synthetic server reads 0 and 120 s. The client reads 1 and 125 s, changing signed skew from +1 to +5 s. |
| F19 | P | Dated refutation | `within_self` | `january1_samples`, `distant_wall_settings` | Synthetic set operations at the 2025 reference instant, to 1970 and 2100 respectively. The example defines distant as beyond a one-day accuracy bound. |
| F21 | P | Unit distinction and refutation | `secondsPerMinute`, `ideal_minute_elapsed`, `elapsedWithin_offsets` | `paused_minute_ends`, `paused_minute_elapsed_error`, `paused_minute_exceeds_tolerance` | One unit minute is 60 SI seconds. The model lets 60 reading ticks span 60 elapsed seconds or 60 plus the suspension. |
| F22 | P | Parametric refutation | `elapsedWithin_offsets` | `paused_minute_exceeds_tolerance` | Any nonnegative tolerance and every ideal unit-rate comparator, with arbitrary origin. Pausing for `B + 1` seconds gives absolute error `B + 1`. “Most” needs a population and a measure. |
| F23 | P | Refutation | `ideal_minute_elapsed` | `paused_minute_ends`, `two_hour_pause` | 7200 seconds paused and then 60 running. The first 60-tick interval from zero takes 7260 elapsed seconds, exceeding 3600. |
| F24 | S | Scoped | | | The reaction itself asserts no proposition. F21–F23 model the adjoining anecdote. |
| F27 | P | Conditional law and refutation | `fixed_supplies` | `historical_host_reading_inaccurate`, `historical_replay_needs_other_reading`, `replay_fixture` | A date-sensitive test can require historical application time. Direct host reads would require an inaccurate host reading at the window start. An injected clock supplies the required date. |
| F28 | P | Compound | `fixed_supplies`, `correcting_ahead_requires_drop` | `replay_fixture`, `backward_correction` | The replay model also applies in production. A clock ahead of the next reference reading must drop to restore exact accuracy there. Necessity of changing a production host to an inaccurate value depends on its deployment contract. |
| F32 | P | Compound | `event_keys_identify_when_times_unique` | `simultaneous_events_share_key`, `consecutive_calls_fail_to_identify` | Distinct event IDs at the same instant collide under every common encoding defined there. Quantized keys can also collide for distinct instants. |
| F33 | P | Compound | `occurrence_stamp_with_accurate_clock` | `recording_and_transaction_stamps_differ_from_occurrence` | Event occurs at 103 s, is recorded at 105 s, and is recorded in a transaction started at 100 s. The two alternate policies fail even with an exact clock. |
| M21 | P | Refutation | `same_bin_same_reading` | `consecutive_calls_cross_tick` | Two successive constructor samples can straddle a modeled millisecond boundary, even with no intervening application action. |
| M22 | P | Compound | `aligned_unit_sampling_finds` | `forward_set_skips_target`, `off_grid_sampling_misses_exact_target` | One-second steps hit a target in an aligned ideal integer window. A wall step skips a whole-second label. An exact nanosecond comparison can miss with a fixed nonzero phase. |
| M23 | P | Parametric refutation | `elapsedWithin_offsets` | `elapsed_across_step`, `elapsed_within_across_step`, `step_exceeds_elapsed_tolerance`, `paused_reading_nondecreasing`, `paused_minute_elapsed_error`, `paused_minute_exceeds_tolerance` | An elapsed interval of `n` seconds crossing a signed step `d` reads `n + d`. Its error magnitude is `abs d`. A nondecreasing but suspended clock can undercount. |
| M28 | P | Literal law and scoped refutation | `integer_timestamp_keys_total`, `exchange_preserves_causality_iff`, `lamport_receive_preserves_causality` | `skewed_exchange_reverses_causality` | Integer keys admit a total order. “Useful” is scoped to preserving a message's send-before-receive edge. Synthetic host skew reverses it, and a logical receive update preserves it. |
| M30 | P | Refutation | `on_deadline_without_dispatch_delay` | `sleep_dispatch_delay_exceeds_request` | Synthetic deadline at 1000 ms and successful dispatch at 1020 ms. |
| M31 | P | Conditional law and refutation | `timer_completion_at_least_requested` | `interrupted_sleep_finishes_early` | The lower bound follows on the modeled timer path. The synthetic interrupted path completes exceptionally after 100 ms on a 1000 ms request. |
| M33 | P | Compound | `exact_reading_embeds_order`, `embedsOrder_nondecreasing`, `millisecond_samples_nondecreasing` | `backward_set_fails_nondecreasing`, `consecutive_calls_tie` | A settable wall reading can decrease. An idealized monotonic API can provide nondecrease while admitting ties. |
| M36 | P | Scoped refutation and extracted fixture | `exact_reading_embeds_order`, `embedsOrder_nondecreasing` | `backward_set_fails_nondecreasing`, `new_york_fold_reverses_readings` | The same wall correction as M33 and the New York fold both reverse observations of increasing instants. Whether physical time itself goes forward is outside the model. |
| M76 | P | Grid law and refutation | `exact_reading_exposes_grid` | `quantized_on_grid`, `millisecond_grid_omits_nanosecond`, `quantized_error` | Integer nanoseconds can represent every integer nanosecond. A millisecond model only emits multiples of 1,000,000 ns, with error in [0, 1,000,000) ns below an ideal reference. |
| M77 | P | Refutation | `exact_reading_identifies` | `consecutive_calls_tie`, `consecutive_calls_fail_to_identify` | The two synthetic calls are at 1 ns and 2 ns in a single millisecond bin. |
| M78 | P | Compound | `exact_reading_embeds_order`, `millisecond_samples_nondecreasing` | `millisecond_samples_fail_to_embed_order`, `backward_set_fails_to_embed_order` | Both a tie and a drop defeat strict temporal order. Nondecrease accepts the tie. |

## Source pins and fixture construction

- **Wall settings, accuracy, sampling, and host skew (F11–F17, F19, F28,
  M22–M23, M33, M36, M78).** POSIX.1-2024, Issue 8, Base Definitions §4.19
  leaves the relationship of the host's epoch count to actual UTC unspecified
  and alignment implementation-defined. The System Interfaces
  `clock_getres`, `clock_gettime`, `clock_settime` DESCRIPTION and APPLICATION USAGE
  describe the epoch clock, implementation-defined resolution and set
  privileges, and a separate monotonic clock that `clock_settime` cannot set.
  The offset, pause and wall-setting traces are synthetic. In particular,
  their step sizes and setting authority are model inputs. The M22 forward
  step adds +1 s at reference second 101, producing readings 100 and 102
  at reference seconds 100 and 101. The backward correction is from reading
  102 at reference 100 to reading 101 at reference 101. Relative sleeps are
  unaffected by realtime sets under the POSIX contract. [POSIX §4.19][epoch]
  · [POSIX clock interfaces][posix-clock]
- **UTC labels and bounded seconds (F16, F19, F27–F28).** The §4.19 arithmetic
  sets `tm_sec`, `tm_min`, `tm_hour`, and zero-based `tm_yday` to zero, and
  takes `tm_year = year - 1900`. This gives nominal epoch second 0 for
  1970-01-01, 1,735,689,600 for 2025-01-01, and 4,102,444,800 for 2100-01-01,
  all at 00:00:00 UTC. The model covers these nonnegative inputs and uses
  `[-2^63, 2^63-1]` as its explicit carrier. The comparisons use a shared
  UTC display policy. F16's 55 is a calendar year-label difference. F19's
  86,400 is a selected nominal-second accuracy threshold. The synthetic
  scenario does not require those settings to succeed on a particular host.
  [POSIX §4.19][epoch]
- **Synchronization context (F15, F17, M28).** RFC 5905 (June 2010) §8
  “On-Wire Protocol” derives offset and round-trip delay from four timestamps.
  §10 “Clock Filter Algorithm” and §11.3 “Clock Discipline Algorithm” describe
  filtering and discipline. No NTP run or synchronization accuracy bound is
  assumed. F17's synthetic client adds an initial 1 s and another 1 s for
  every completed 30 reference seconds over the sample interval [0, 120] s.
  [RFC 5905 §8][ntp] · [RFC 5905 §11.3][ntp-discipline]
- **Pause and duration units (F13, F21–F24, M23).** BIPM SI Brochure,
  9th ed. (2019), English text updated 2026, PDF asset version 7.0, §4 Table 8
  gives `1 min = 60 s`. PDF SHA-256
  `5442eea2c680caf77a9d96879205a97f57c7c270b98a0bd0126c18fefe47e02c`.
  F23's first-post CentOS/KVM account motivates the synthetic pause. The
  clock is tick-aligned at 0, holds until 2 × 3600 reference seconds, then
  advances one tick per elapsed SI second. The post supplies no reproducible
  hypervisor configuration or observed trace. The model assumes a stopped
  counter, with its support starting at elapsed second 0. [SI Brochure][si]
  · [First post, dated capture][first]
- **Injection and sampled resolution (F27–F28, M21, M76–M78).** Java SE 21
  `java.time.Clock.fixed` always provides its supplied instant and is
  documented for testing. Historical production replay is a synthetic use of
  that same logical policy. For the call pair, Java SE 21 `Date()` documents
  initialization to the time of allocation with millisecond precision.
  `Instant.now(Clock)` is the explicit-clock alternative.
  `Clock.tickMillis` truncates the returned instant's nano-of-second to
  milliseconds and allows caching. `Clock.millis` exposes a millisecond
  count. The Lean model encodes the integral nanosecond coordinate of the
  instant, from an ideal source and without caching, as
  `(referenceNs / 1000000) * 1000000`. The modeled samples are
  999,999/1,000,000 ns across a boundary and 1/2 ns inside the same bin.
  In M22's separate phase case, all sample instants are
  `1 + n × 10^9` ns for `0 ≤ n ≤ 2`. None equals the exact target
  `10^9` ns. A formatted label comparison would have a different predicate.
  [Java `Clock.fixed`][java-fixed] · [Java `Date()`][java-date]
  · [Java `Instant.now(Clock)`][java-instant] · [Java `Clock.tickMillis`][java-tick]
  · [Java `Clock.millis`][java-millis] · [POSIX resolution query][posix-clock]
- **Timestamp provenance (F32–F33).** PostgreSQL 17.0 manual §9.9.5
  “Current Date/Time” specifies that `CURRENT_TIMESTAMP` denotes transaction
  start and stays fixed within the transaction. `clock_timestamp()` samples
  at the call. The synthetic transaction starts at second 100, the event
  occurs at 103, and recording samples at 105. The other F32 witness simply
  assigns two distinct IDs to reference instant 100 on a shared grid. Neither
  fixture claims a database incident. [PostgreSQL 17 manual][postgres]
  · [17.0 documentation source][postgres-pin]
- **Causal order (M28).** Lamport, *Time, Clocks, and the Ordering of Events in
  a Distributed System*, CACM 21(7), July 1978, pp. 558–565. “Logical Clocks”
  supplies the Clock Condition and implementation rule IR2(b). “Ordering the
  Events Totally” breaks logical timestamp ties by a fixed order of processes.
  The Lean trace has one message and one happens-before edge. It uses
  `max(sent, receiver) + 1` for the receive rule. A synthetic send at
  reference second 100 has host reading 102, while receive at reference
  second 101 has host reading 101. Arbitrary distributed event order or
  utility beyond the stated edge is outside this check. [Lamport 1978][lamport]
- **Relative sleep (M30–M31).** Java SE 21 `Thread.sleep(long)` names timer
  and scheduler precision and `InterruptedException`. POSIX.1-2024
  `nanosleep` DESCRIPTION and RETURN VALUE allow overruns due to rounding
  or scheduling, specify the lower bound conditional on lack of signal
  interruption, and describe `EINTR`. The synthetic traces start at 0 ms.
  The timer path has a 1000 ms deadline, becomes runnable at 1000, and
  dispatches at 1020. The interrupted path becomes runnable and completes
  exceptionally at 100 ms. Java's exceptional path supplies no inference
  about the normal-return lower bound. [Java `Thread.sleep(long)`][java-thread]
  · [POSIX `nanosleep`][posix-sleep]
- **New York fold (M36).** IANA tzdata2025b, archive SHA-256
  `11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474`.
  The source is `northamerica`, zone `America/New_York`, modern `-5:00 US E%sT`
  era and `Rule US 2007 max - Nov Sun>=1 2:00 0 S`. Compile the extracted
  file with `zic -d out northamerica`, then run
  `zdump -V -c 2025,2026 out/America/New_York`. The November rows are
  2025-11-02 05:59:59 UTC with −14,400 s giving 01:59:59 EDT, and
  06:00:00 UTC with −18,000 s giving 01:00:00 EST. Support for this fixture is
  these two instants. §4.19 gives nominal second 1,762,063,200 at the cut.
  Adding the respective offsets gives wall coordinates 1,762,048,799 and
  1,762,045,200. The existing main tests check the civil projections on each
  side. The batch uses those transition facts to check the same nondecrease
  predicate used for the synthetic backward set, using core integer
  arithmetic. [tzdata2025b][tz] · [Baseline civil projection checks][zone-tests]

All inputs above are available as Lean literals or functions. The checks
perform no network queries, clock reads or writes, or sleeps.

## Reproduce

```sh
lake build --wfail DatetimeFalsehoodClockTests
lake env lean -DwarningAsError=true tests/numeric/datetime-falsehoods/Clock.lean
make check CHECK_TARGETS=DatetimeFalsehoodClockTests
```

`Init` is the only direct import. It is supplied by the pinned Lean toolchain.
The Lake regression target is included in the repository's `make check` target
list.

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[preprint]: https://doi.org/10.5281/zenodo.17070518
[first]: https://web.archive.org/web/20261116233710id_/https://infiniteundo.com/post/25326999628/falsehoods-programmers-believe-about-time
[sequel]: https://web.archive.org/web/20261116233739id_/https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time
[epoch]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19
[posix-clock]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/clock_getres.html
[posix-sleep]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/nanosleep.html
[ntp]: https://www.rfc-editor.org/rfc/rfc5905.html#section-8
[ntp-discipline]: https://www.rfc-editor.org/rfc/rfc5905.html#section-11.3
[si]: https://www.bipm.org/documents/20126/41483022/SI-Brochure-9-EN.pdf/2d2b50bf-f2b4-9661-f402-5f9d66e4b507?version=7.0&download=true
[java-fixed]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/time/Clock.html#fixed(java.time.Instant,java.time.ZoneId)
[java-date]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/util/Date.html#%3Cinit%3E()
[java-instant]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/time/Instant.html#now(java.time.Clock)
[java-tick]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/time/Clock.html#tickMillis(java.time.ZoneId)
[java-millis]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/time/Clock.html#millis()
[java-thread]: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/Thread.html#sleep(long)
[postgres]: https://www.postgresql.org/docs/17/functions-datetime.html#FUNCTIONS-DATETIME-CURRENT
[postgres-pin]: https://github.com/postgres/postgres/blob/REL_17_0/doc/src/sgml/func.sgml
[lamport]: https://lamport.azurewebsites.net/pubs/time-clocks.pdf
[tz]: https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
[zone-tests]: https://github.com/hiloopai/silmaril-lean/blob/57d6988480bfb554f18e676a6c66435de3666922/Silmaril/Numeric/TimeZone/Tests.lean#L43-L46
