# Dated daylight saving policies

Import `Silmaril.Numeric.TimeZone.Policy.Thms` for the policy API and laws.
`PolicySchedule.ofChanges?` takes a zone name, whole Unix seconds `start` and
`stop`, the `OffsetPolicy` in force at `start`, and subsequent effective cuts.
It checks a nonempty half-open interval `[start, stop)` and strictly increasing
interior cuts. The producer supplies the source interpretation, including
`baseSeconds` (IANA `STDOFF` for these fixtures) and signed `savingSeconds`
(`SAVE`). The effective offset is their sum. A cut is inclusive and can
change either component while keeping the same total. `policyAt?` returns the
active pair at nanosecond precision within that scope.

`PolicySchedule.namedZone` projects every cut to the existing named-zone
table. `policyAt_map` proves that the total of the active pair is exactly
what the underlying rules use. `policyAt_isSome_iff` identifies the support.

For checked TZif v2/v3 data, import `Silmaril.Formats.TZif.LocalTypes.Defs`.
`Block.localTypeAt?` uses the same interval admission as `Block.toSchedule?`
and returns the active `LocalType` on that interval. Its signed total offset,
DST indicator and designation bytes are wire metadata. The designation can
stay the same when the DST indicator changes. A raw type supplies no
`STDOFF`/`SAVE` decomposition or saving magnitude. [Bounded TZif profile](tzif.md) · [RFC 9636 §3.2](https://www.rfc-editor.org/rfc/rfc9636.html#section-3.2)

## Inputs to the civil-noon bridge

- `zone.rules.offsetAt? instant` gives the signed effective offset in
  nanoseconds on nominal Unix coordinates. `zone.Supports instant` gives the
  interval predicate. `Rules.offsetAt_isSome_iff` connects coverage and lookup.
- `zone.toLocal? instant` gives the wall reading. `zone.resolveLocal wall`
  classifies the wall reading as `noSolution`, `unique`, or `ambiguous`. A
  `noSolution` answer means zero preimages **within the supplied interval**
  and can reflect a coverage edge or a clock gap. `NamedZone.mem_resolveLocal_iff`
  gives both directions of the exact round trip. For Gregorian civil readings
  use `zone.rules.civilCandidates?`, which reports invalid dates separately.
- `zone.rules.OffsetsWithin lower upper` is a segment-wise bound on the total
  offset in signed nanoseconds. `Rules.offsetAt_bounds` turns it into an
  inclusive bound at every instant where lookup returns an offset.
  `Rules.resolver_spread_bound` bounds the difference between earliest and
  latest preimages by `upper - lower` when both exist. These laws apply to
  the supplied schedule and its covered instants.

## IANA fixtures

The latest IANA release as of 25 March 2026 was 2026a, published 2 March.
The fixtures use its default `europe` and `australasia` sources, including
the negative-saving Dublin rules in `europe`.
The release also describes a rearguard representation with Dublin DST flags
reversed after 1971-10-31 02:00 UTC and the same UTC offsets. The raw flag is
therefore tied to the representation being read. [IANA 2026a release](https://data.iana.org/time-zones/releases/) · [Dublin `Zone` and `Eire` rules](https://github.com/eggert/tz/blob/2026a/europe#L502-L555) · [Lord Howe `Zone` and `LH` rules](https://github.com/eggert/tz/blob/2026a/australasia#L191-L214)

| Fixture and half-open UTC coverage | Source interpretation and cuts checked |
| --- | --- |
| `Europe/Dublin`, 2025-01-01 to 2026-01-01 | Base +01:00, winter saving −01:00 (total +00:00, `GMT`, DST flag set), summer saving zero (total +01:00, `IST`, flag clear). 30 March and 26 October at 01:00 UTC produce a one-hour gap and fold. |
| `Australia/Lord_Howe`, 2025-01-01 to 2026-01-01 | Base +10:30, summer saving +00:30 (total +11:00, flag set), winter saving zero (total +10:30, flag clear). 5 April at 15:00 UTC folds 01:30–02:00 on local 6 April. 4 October at 15:30 UTC skips 02:00–02:30 on local 5 October. |
| `Europe/Dublin`, 1968-10-26 to 1968-10-28 | On 26 October at 23:00 UTC, the `GB-Eire` era with base zero and saving +01:00 gives way to the `Eire` era with base +01:00 and zero saving. Both sides use total +01:00 and `IST`. The raw flag changes from set to clear. The cut has a unique wall preimage. |

The regression checks the bounds, initial total and complete interior rows
against the TZif fixtures by kernel reduction, along with signed saving,
raw types, UTC coverage edges, wall gap and fold boundaries, and both exact
nanosecond round trips through the Lord Howe fold. The source policy rows
are supplied transcriptions. The scope is these explicit cuts on nominal
Unix time. Calendar-rule expansion, IANA compilation, inferred decompositions,
POSIX footer execution, future or historical extrapolation, leap seconds,
and solar calculations are outside this profile.

## Reproduce

Run from the repository root. The two archives and the three generated
files are pinned by SHA-256. `zic -r` clips each fixture and supplies a final
exclusive cut for the existing TZif profile.

```sh
dst_repo=$PWD
dst_tmp=$(mktemp -d)
(
  set -eu
  cd "$dst_tmp"
  curl -fsSLO https://data.iana.org/time-zones/releases/tzcode2026a.tar.gz
  curl -fsSLO https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz
  sha256sum -c <<'HASHES'
f80a17a2eddd2b54041f9c98d75b0aa8038b016d7c5de72892a146d9938740e1  tzcode2026a.tar.gz
77b541725937bb53bd92bd484c0b43bec8545e2d3431ee01f04ef8f2203ba2b7  tzdata2026a.tar.gz
HASHES
  tar -xzf tzcode2026a.tar.gz
  tar -xzf tzdata2026a.tar.gz
  make zic zdump
  ./zic -b slim -r @1735689600/@1767225600 -d modern europe australasia
  ./zic -b slim -r @-37324800/@-37152000 -d history europe
  sha256sum -c <<'HASHES'
47a011aef45f0d3848f6f9744505d6a7a99bb6d8dff585f38257e01d450ec4ed  modern/Europe/Dublin
b0850fe5f73ac9ffe9930bd7d8843a45620642bf6e5c1980a3569ae639bfd26d  modern/Australia/Lord_Howe
5f3d3efa02d076adff1fbde76c9af050df67f9ef0ea1afd8a89d1c90d900d199  history/Europe/Dublin
HASHES
  dst_fixtures="$dst_repo/tests/numeric/daylight-saving"
  cmp modern/Europe/Dublin "$dst_fixtures/Dublin-2025.tzif"
  cmp modern/Australia/Lord_Howe "$dst_fixtures/Lord_Howe-2025.tzif"
  cmp history/Europe/Dublin "$dst_fixtures/Dublin-1968.tzif"
  ./zdump -V -c 2025,2026 "$PWD/modern/Europe/Dublin" "$PWD/modern/Australia/Lord_Howe"
  ./zdump -V -c 1968,1969 "$PWD/history/Europe/Dublin"
)

lake build --wfail +Silmaril.Numeric.TimeZone.Policy.Thms +Silmaril.Formats.TZif.LocalTypes.Defs +Silmaril.Data.IncludeBytes
lake env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/daylight-saving/Regression.lean
make check CHECK_TARGETS='+Silmaril.Numeric.TimeZone.Policy.Thms +Silmaril.Formats.TZif.LocalTypes.Defs'
```
