# Batch Z source notes

[Inventory PR #5569 at 7fbac3b][inventory] fixes the numbered readings from
the two Infinite Undo posts. [Zone.lean](Zone.lean) checks the supplied inputs
with Lean's kernel. The table below identifies the corresponding IANA source
rows and states the support of each fixture. Historical fixtures before 1970
describe the selected tzdb compilation. They carry no guarantee about the
extent or precision of the historical record.

UTC inputs and offsets in the source table use integral **nominal seconds**.
Lean's zone APIs use signed **nominal nanoseconds**. Wall labels are proleptic
Gregorian with a uniform wall day of 86,400 nominal seconds, and an ISO weekday
index with Monday zero. A rule applies the new offset starting at the cut.
A scheduled local boundary at a cut adds the offset from 1 ns before the cut
to the cut instant itself. A candidate means a preimage in the specified
half-open support. Fixed offsets have total support in the mathematical model.

## IANA 2025b

The archive SHA-256 is
`11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474`.
The fixtures use the default source profile with glibc `zic` 2.41
(Debian 2.41-12+deb13u4), including the vanguard Dublin policy.
[Archive][tz] · [Tagged sources][tz-source]

| Rows | IANA 2025b source lines | Half-open UTC support and selected observations |
| --- | --- | --- |
| F01a, M01, M04, M05, M58, M69 | `northamerica` 188–189, 341–346 | New York 2025-01-01 to 2026-01-01, with −18,000 initially and cuts 1741503600 → −14,400, 1762063200 → −18,000. The separate 2026-01-01 to 2026-04-01 spring fixture has cut 1772953200 → −14,400 with the same initial offset. M04 uses the initial local boundary `02:00` and the `Sun>=8` March rule. M01's two UTC samples straddle the New York spring cut by one second while London remains at zero. |
| M01, M05, M35, M58 | `europe` 502–506, 568–569 | London 2025-01-01 to 2026-01-01, with zero initially and cuts 1743296400 → +3,600, 1761440400 → 0. M35 uses 2025-01-15 and 2025-07-15 at 00:00 UTC, with fixed zero as the ordinary UTC control. “Uses GMT” can describe winter in this reading. |
| M05, M18, M20, M49, M57 | `asia` 2995–2997, 1309–1316 | Kathmandu and Kolkata 2025-01-01 to 2026-01-01 have no cuts and offsets +20,700 and +19,800. The common comparison instant is 2025-01-15 00:00 UTC. Historical Kathmandu is supported from 1985-12-31 to 1986-01-02, with +19,800 → +20,700 at 504901800. Both `RULES` fields are `-`, so both savings are zero in the source policy. |
| M06, M59 | `australasia` 208–213 | Lord Howe 2025-01-01 to 2026-01-01, with base +37,800 and initial saving +1,800. The saving drops to zero at 1743865200 and returns to +1,800 at 1759591800. These are also −1,800 and +1,800 effective jumps. |
| M16 | `australasia` 792–800 | Apia 2011-12-29 to 2012-01-02, with −36,000 → +50,400 at 1325239200. UTC 2011-12-30 10:00 advances the wall clock from the last nanosecond of Thursday to the start of Saturday. The proof checks every wall reading on Friday. |
| M17 | `asia` 85–87, 653–657. `australasia` 713–715, 793–800. `zone1970.tab` 63, 350 | Shanghai, Kabul, Apia and Pago Pago 2025-01-01 to 2026-01-01 have no cuts and offsets +28,800, +16,200, +46,800 and −39,600. Compare at 2025-01-15 00:00 UTC. Shanghai represents the selected Beijing-time policy. Geography is input, with the border and island-group scopes below. |
| M19 | `europe` 1438–1439 | Paris, 1910-01-01 to 1911-01-01, has +561 throughout. Compare at the inclusive beginning to a fixed zero offset in the nominal coordinate. |
| M29 | `europe` 944–949. `africa` 1345–1348 | Brussels 1918-11-10 to 1918-11-13, +3,600 → 0 at −1613826000. The Monday fold contains 11:30. Khartoum 2000-01-14 to 2000-01-17, +7,200 → +10,800 at 947930400. The Saturday gap contains 12:30. Both use a local time-of-day window [09:00, 17:00). Monday also illustrates a weekday policy. |
| M56 | Every data row in `zone1970.tab` with the default compiled tree | Single UTC snapshot at 2025-01-15 00:00. The Lean input contains every key grouped by total offset. It checks 312 rows, 312 distinct keys and 37 distinct offsets. The ideal longitude model counts 24 equally spaced 15° bands with one hour step per band. |
| M59 | `europe` 480, 529, 532, 545–547 | Dublin 2025-01-01 to 2026-01-01, base +3,600 and initial saving −3,600, switches to saving 0 at 1743296400 and back to −3,600 at 1761440400. Dublin 1968-10-26 to 1968-10-28 switches from base/saving (0, +3,600) to (+3,600, 0) at −37242000. The total is +3,600 on both sides. The raw DST bit changes from one to zero in 1968, with unchanged designation IST. |
| M60 | `northamerica` 188–189, 494–499, 813–819 | Denver and Phoenix 2025-01-01 to 2026-01-01, initially −25,200. Denver goes to −21,600 at 1741510800 and back to −25,200 at 1762070400. Phoenix has no cuts. The common samples are 2025-01-15 and 2025-07-15 at 00:00 UTC. |

The New York 2025 schedule comes from the shared Numeric fixture introduced
by [#5574][bounded-zone-pr]. The spring 2026 excerpt for M04 is a separate
window. [Shared New York 2025 fixture][shared-new-york]

M17's China–Afghanistan border uses Natural Earth **5.1.2**,
`geojson/ne_10m_admin_0_countries.geojson`, SHA-256
`239eec57ac17f100a11e2536cffc56752c318b50ae765b0918ff7aab4ce8f255`.
Select `ADM0_A3` codes `CHN` and `AFG`. Form unordered endpoint pairs from
consecutive points in each polygon ring and intersect the two sets. This
gives 39 shared edges, including the edge from (74.366137, 37.14776) to
(74.368308, 37.167061) in longitude/latitude degrees. The Samoa comparison
takes the `WS` and `AS,UM` representatives from `zone1970.tab` and compares
the two island-group clocks across the date line. Geography enters the
comparison by selecting the two pairs. [Natural Earth file][natural-earth]

M20 uses [RFC 9636 §3.2][tzif], October 2024. Its `utoff` field is a signed
four-octet integer count of seconds added to universal time. `Offset.ofSeconds`
models the conversion to nanoseconds. The 0.5-second fixed offset is an
invented value from the more general numeric carrier. Baseline
[`TimeZone.Tests`][zone-tests] checks the Kathmandu 1985 cut and has a
fixed +05:45 forward/inverse pair for M57.

M59's flags are separate observations from the compiled profile. Both Lord
Howe just after 1759591800 and Dublin winter use `isdst=1`, with respective
source savings +1,800 and −3,600. The `zdump` command below reproduces those
flags and the equal-total Dublin cut. The landed
[`signed_saving`, `wire_fields`, and `same_offset_policy_cut` checks][dst-tests]
exercise these same cases from IANA 2026a bytes. Their archive and generated
fixture pins are in the [dated daylight-saving guide][dst-guide].

## F01 and M69 boundaries

The F01a wall-midnight day indexes 20156, 20157, 20394 and 20395 are
2025-03-09, 2025-03-10, 2025-11-02 and 2025-11-03, respectively.
Subtract each active offset from local epoch-day × 86,400 and check the
result against all candidates. The two nominal differences are 82,800 and
90,000 seconds. To obtain elapsed **SI seconds** for these ordinary endpoints,
use the IERS step-era schedule and add the effective TAI−UTC value to the
nominal second. The four endpoints are in support with the same +37-second
correction. The [Unix clock guide][leaps] pins `Leap_Second.dat` through
Bulletin C 72, including SHA-256
`6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7` and support
[1972-01-01, 2027-06-28) UTC.

F01b is covered by the existing
[`UnixClock.Schedule.midnight_succ`][unix-thms] and the
[`lastLeapMidnight`, `afterLastLeap` and 2016 leap-label checks][unix-tests].
The two TAI midnight counts there are 1483142436 and 1483228837, with a
difference of 86,401 SI seconds. The historical insertion is specified in
[IERS Bulletin C 52][leap52], SHA-256
`e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0`.
`FixedNominalDay` is scoped to uniquely resolved adjacent local midnights.

M69 checks a date-only interval in the fixed-offset model and multiple
instants surviving date-only and time-only selection in the bounded New York
model. For a full ordinary reading it checks fixed-offset uniqueness and
the two-sided failure of uniqueness in a gap and a fold. These observations
use the [ordinary nominal zone relation][zone-guide]. A physical preimage of
a nominal value uses the separate [Unix clock relation][leaps]. The zone
inverse takes exact ordinary wall labels and a supplied nominal rule.

The institution example uses the same New York 2025 schedule and refutes a
singleton inverse at 01:30 inside the November fold. M69 checks 01:00 at the
fold boundary and also covers a gap, date-only and time-only observations.
F01a uses the shared schedule to compare consecutive midnight candidates.
[Institution fold result][institution-fold]

## Simplified models and limits

The synchronized seasonal jurisdictions, fixed-date 2026 March rule,
nighttime cuts, ideal bands, flag table, two distinct fixed-offset keys, and
M60 skew readings are invented controls. M05/M58 select signed jumps only
in windows whose changes are supplied as seasonal. M20 and M59 retain source
`STDOFF` and `SAVE` separately. M60's skew example illustrates the reading
equation with signed additive errors in common units. The catalog examples
use exact simultaneous readings. The formulas have no deployment or
future-rule prediction claim.

## Reproduction

Source extraction is a separate step. Lean uses the transcribed rows and
performs no source downloads. To reproduce the offsets from the archive,
run the following in an empty working directory with glibc `zic` 2.41
and Python 3.13.

```sh
curl -fsSLO https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
sha256sum -c <<'HASH'
11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474  tzdata2025b.tar.gz
HASH
tar xzf tzdata2025b.tar.gz
zic -d compiled africa antarctica asia australasia europe northamerica southamerica etcetera backward
export TZDIR="$PWD/compiled"
zdump -V -c 2025,2027 America/New_York Europe/London Australia/Lord_Howe \
  Europe/Dublin America/Denver America/Phoenix
zdump -V -c 1968,1969 Europe/Dublin
zdump -V -c 1918,1919 Europe/Brussels
zdump -V -c 2000,2001 Africa/Khartoum
zdump -V -c 2011,2012 Pacific/Apia
zdump -V -c 1985,1987 Asia/Kathmandu
zdump -V -c 1909,1912 Europe/Paris
```

The Python snippet emits the M56 groups in Lean order and can also recover
the before/after samples or convert an ISO UTC endpoint to a nominal second
with `int(utc.timestamp())`. Use `cut - 1` and `cut` for the two integral
seconds around a UTC cut, and Euclidean day division by 86,400.

```python
from datetime import datetime, timezone
from pathlib import Path
from zoneinfo import ZoneInfo
import json

utc = datetime(2025, 1, 15, tzinfo=timezone.utc)
root = Path("compiled")
groups = {}
for row in Path("zone1970.tab").read_text().splitlines():
    if not row or row.startswith("#"):
        continue
    key = row.split("\t")[2]
    with (root / key).open("rb") as stream:
        zone = ZoneInfo.from_file(stream)
    offset = int(utc.astimezone(zone).utcoffset().total_seconds())
    groups.setdefault(offset, []).append(key)
print(sum(map(len, groups.values())), len(groups))
for offset, keys in sorted(groups.items()):
    print(offset, json.dumps(keys))
```

From the repository root, Lake's test target builds the same leaf used by
`make check`.

```sh
lake build --wfail +Silmaril.Numeric.TimeZone.Thms +Silmaril.Numeric.TimeZone.Named.Iana2025b.Defs +Silmaril.Numeric.TimeZone.Policy.Thms +Silmaril.Numeric.UnixClock.Thms
lake build --wfail DateTimeFalsehoodsZoneTests
lake env lean -DwarningAsError=true tests/numeric/datetime-falsehoods/Zone.lean
```

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[tz]: https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
[tz-source]: https://github.com/eggert/tz/tree/2025b
[natural-earth]: https://github.com/nvkelso/natural-earth-vector/blob/v5.1.2/geojson/ne_10m_admin_0_countries.geojson
[tzif]: https://www.rfc-editor.org/rfc/rfc9636.html#section-3.2
[zone-tests]: ../../../Silmaril/Numeric/TimeZone/Tests.lean
[dst-tests]: ../daylight-saving/Regression.lean
[dst-guide]: ../../../docs/projects/numerics/daylight-saving.md
[leaps]: ../../../docs/projects/numerics/unix-clock.md#signed-leap-schedule-and-published-support
[leap52]: https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52
[unix-thms]: ../../../Silmaril/Numeric/UnixClock/Thms.lean
[unix-tests]: ../../../Silmaril/Numeric/UnixClock/Tests.lean
[zone-guide]: ../../../docs/projects/numerics/time-zone-rules.md
[bounded-zone-pr]: https://github.com/hiloopai/silmaril-lean/pull/5574
[shared-new-york]: ../../../Silmaril/Numeric/TimeZone/Named/Iana2025b/Defs.lean
[institution-fold]: ../../../Silmaril/Project/Room/Datetime/Thms.lean
