# Deployed time policy fixtures

Batch P of the [pinned Infinite Undo inventory][inventory], PR [#5569][inventory-pr]
at `7fbac3b1245a730ce0d65114236b9fab8cf8e6d0`. The batch has 13 planned rows
and zero baseline-only or scope-only rows. [Policy.lean](Policy.lean) imports
the public zone, named-zone and database theorem headers from main.

## Coordinates and IANA inputs

The supplied tables use signed nominal Unix seconds for cuts and signed
seconds east of UTC for total offsets. `NamedZone` embeds these exactly in
the library's nanosecond coordinates. Wall ticks count from the local
1970-01-01 origin on uniform Gregorian days. A wall reading is a numeric
model of the displayed fields. Offset observations, record lookup results,
and local occurrence selections have distinct types.

| Release | SHA-256 of the compressed release |
| --- | --- |
| [2025b][tz2025b] | `11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474` |
| [2023b][tz2023b] | `9b78fd264f95611fe987a95721456cd5aac9f55e6915be4a9ca2997bc7ce0e6c` |
| [2023c][tz2023c] | `3f510b5d1b4ae9bb38e485aa302a776b317fb3637bdb6404c4adf7b6cadd965c` |

Extract matching archives into `2025b`, `2023b`, and `2023c` directories
and run the following from their parent directory. The fixtures were checked
against glibc `zic` and `zdump` 2.41. Convert listed UTC cuts to nominal
seconds with `date -u -d 'YYYY-MM-DD HH:MM:SS UTC' +%s`. To inspect
an individual observation, load the compiled zone with Python
`ZoneInfo.from_file`, project a UTC-aware datetime with `astimezone`,
and read `utcoffset().total_seconds()`.

```sh
zic -d "$PWD/out-2025b" 2025b/{africa,antarctica,asia,australasia,backward,etcetera,europe,factory,northamerica,southamerica}
TZDIR="$PWD/out-2025b" zdump -V -c 2025,2026 America/New_York America/Chicago America/Los_Angeles
for release in 2023b 2023c; do
  zic -d "$PWD/out-$release" "$release/asia"
  TZDIR="$PWD/out-$release" zdump -V -c 2023,2024 Asia/Beirut
done
```

| Input | Exact source and support |
| --- | --- |
| UTC, GMT, Kathmandu (F08–F10, F18, M61) | 2025b `etcetera` rows `Etc/UTC` and `Etc/GMT` at zero, and `asia` zone `Asia/Kathmandu` final `5:45 - %z` row. Clip to [2025-01-01, 2025-01-02) UTC. At 2025-01-01 00:00 UTC the local fields are 00:00 and 05:45. |
| New York (M62–M64, M71–M72) | 2025b `northamerica` zone `America/New_York` final `-5:00 US E%sT` row and `Rule US 2007 max` March/November rows. Clip to [2025-01-01, 2026-01-01) UTC. Initial −18000. March 9 07:00 UTC switches to −14400. November 2 06:00 UTC switches to −18000. The local appointment on November 2 at 01:30 has wall-second coordinate 1762047000 (encode its fields as if UTC for the wall coordinate only). Subtract each offset to obtain 05:30 UTC (1762061400) and 06:30 UTC (1762065000). |
| US city offsets (M71–M72) | 2025b `northamerica` last `America/Chicago` (`-6:00 US C%sT`) and `America/Los_Angeles` (`-8:00 US P%sT`) rows, with the `America/New_York` row above. The January 1 query is 00:00 UTC. Chicago and Los Angeles are clipped to [2025-01-01, 2025-01-02) UTC, with −21600 and −28800 throughout the supplied day. New York and Chicago coverage comments identify Maine and the Florida panhandle counties. |
| Beirut (M02–M03, M64) | Both releases use the `asia` zone `Asia/Beirut` final `2:00 Lebanon EE%sT` row. In 2023b, `Rule Lebanon 2023 only - Apr 21 0:00 1:00 S` yields 2023-04-20 22:00 UTC. In 2023c, `Rule Lebanon 1993 max - Mar lastSun 0:00 1:00 S` yields 2023-03-25 22:00 UTC. Both supplied tables cover [2023-03-24, 2023-04-22) UTC and start at +7200. At the inclusive cut they switch to +10800. At the common 2023-04-01 00:00 UTC query, their predicted local fields are 02:00 and 03:00. |
| Alias (M64) | 2025b `backward` has `Link America/New_York US/Eastern`. The synthetic partial database supplies the alias alone and permits one hop. Adding the New York record restores answers on the New York support above. |

Each interval is the supplied fixture's support. In M64, a separate synthetic
deployment of 2023b clips support further to [2023-03-24, 2023-04-01) UTC. Its
exclusive endpoint shows the difference between a missing wall answer and a
missing database key. No extrapolation policy is supplied. In M02 the two
common-support predictions are relative to the same nominal instant and a
zero-offset reference. The 2023b fixture also predicts a temporal change from
April 1 to its April 20 cut. The releases describe predictions and revisions for
the key `Asia/Beirut`. Actual observance by people and institutions is outside
the model.

For M03, the release instants are the top `NEWS` headings of 2023b and 2023c.
Parse the shown `-0700` offsets with `date -u -d '2023-03-23 19:50:38 -0700' +%s`
and `date -u -d '2023-03-28 12:42:14 -0700' +%s`. These give 1679626238 and
1680032534. Subtracting the first from the old cut (1679781600) gives 155362
nominal seconds, or 43 h 9 min 22 s. Seven days (604800 s) is the threshold of
the illustrative notice policy. This measures release-to-cut lead time. Timing
of a government announcement, notification receipt, and whether a window is
adequate for a particular deployment remain outside the model.

## Configuration and application scope

- POSIX.1-2024 (Issue 8), [`tzset`, DESCRIPTION][posix-tz], says `TZ` supplies
  the time conversion information used by functions such as `localtime` and
  `strftime`. An absent `TZ` leaves an implementation-defined default.
  The redeployment and client/server configurations are synthetic.
  In F10 the production context changes while both test contexts use UTC.
  The checked observations concern the configured wall projection of one
  instant. Host synchronization and support for particular pathname spellings
  across POSIX implementations lie outside that model.
- Python [3.13.0 `datetime`][py-datetime], “Aware and Naive Objects”,
  [`datetime.fromisoformat`][py-parse] and [`datetime.astimezone`][py-convert],
  supplies the two M61 operations. A UTC-aware instant projected into Kathmandu
  gives 05:45 with offset +05:45. Parsing the offset-free spelling preserves
  00:00 with no offset evidence. The Lean parse input is already-decoded
  fields. A direct `astimezone` call on a naive object can instead interpret it
  in the system local zone, as documented. The example quantifies over modeled
  operations and carries no claim covering every parser or arithmetic API.
- Python [3.13.0 `zoneinfo`][py-zoneinfo], “Using ZoneInfo,” documents
  `fold=0` using the offset before an ambiguous transition and `fold=1`
  using the offset after it. The synthetic one-site appointment uses the two
  IANA-derived occurrences above. The Lean inverse retains both. The application
  can ask for either endpoint, or require a unique occurrence and get no result.
  The existing [zone regression][zone-tests] checks the same APIs at the
  01:00 fold boundary, and [database regressions][db-tests] exercise traced
  lookup with known and missing alias targets.

The Python examples can be reproduced with the compiled 2025b files. They
were reproduced using CPython 3.13.5 against the documented 3.13.0 contracts.

```python
from datetime import datetime, timezone
from zoneinfo import ZoneInfo

def load(key):
    with open("out-2025b/" + key, "rb") as source:
        return ZoneInfo.from_file(source)

parsed = datetime.fromisoformat("2025-01-01T00:00:00")
assert parsed.tzinfo is None
print(parsed.replace(tzinfo=timezone.utc).astimezone(load("Asia/Kathmandu")))

new_york = load("America/New_York")
for fold in (0, 1):
    print(datetime(2025, 11, 2, 1, 30, tzinfo=new_york, fold=fold).astimezone(timezone.utc))
```

## South Australian holiday (M26)

The South Australia [Public Holidays Act 2023 (No. 39 of 2023)][sa-act],
authorised consolidation 28 March 2024 to 9 September 2026, §4(a), declares
“the part of the day from 7pm to 12 o'clock midnight” on 24 December
(Christmas Eve) a part-day public holiday. The model uses 24 December 2025
in South Australia. The Act's history records commencement of the applicable
provision on 1 January 2024. [SafeWork SA's 2025 table][safework] corroborates
the 7 pm to midnight interval. The authorised PDF's SHA-256 is
`66a422c194f008d6ea1e94ca7ba28471e80a3408011f53a218b6a80eab741d55`.
The SafeWork page retrieved on 30 November 2026 has SHA-256
`bf41d8efbce01e2581b7474ef29f61aeaf5b1f7d9c01144e6ac4cb25241816ad`.

Taking local midnight at the start of December 24 as 0, multiply 19 and 24
by 3600 to obtain the half-open local interval [68400, 86400). Its difference
is 18000 nominal local seconds, or five local clock hours. Midnight at the
end is the boundary with the next date. The fixture describes the §4(a)
holiday only. The legal effect of other provisions, dates, and jurisdictions
is outside its scope.

## US jurisdiction and locality keys (M71–M72)

The 2024 annual edition of 49 CFR title 49 (revised October 1, 2024) supplies
the relevant boundaries for the January 2025 query. [§71.4][cfr-71-4] puts the
region east of the §71.5 boundary and west of its Atlantic limit, including all
of Maine, in Eastern time. [§71.5(f)][cfr-71-5] runs the Florida boundary from
southwest Georgia through the Apalachicola River, the Jackson River and the
Intracoastal Waterway, then down the west line of Gulf County. [§71.6(a)][cfr-71-6]
places the region west of that Eastern/Central boundary and east of the
Central/Mountain boundary in Central time. [§71.9(a)][cfr-71-9] describes the
Mountain/Pacific boundary in Oregon. [§71.10][cfr-71-10] places the contiguous
region west of that boundary in Pacific time. In the 2024 United States Code,
[15 USC §261][usc-261] specifies standard offsets relative to UTC,
[§263][usc-263] names Eastern, Central and Pacific as the second, third and fifth
zones, and [§260a(a)][usc-260a] defines the daylight advancement period. The
query occurs in January, outside that period.

The US Census [2024 National Places Gazetteer][gaz] ZIP (SHA-256
`cf262fc92b2326f7a8c62a89d156a60eb17d64d6d35f7a62310c43bb08972c06`)
contains `2024_Gaz_place_national.txt`. Select these `GEOID` rows and read
`USPS`, `NAME`, `INTPTLAT`, and `INTPTLONG`. The coordinates are signed
decimal degrees. Miami is east of the Florida boundary, Pensacola is west of
it, Portland ME falls under the Maine clause, and Portland OR lies west of the
Oregon boundary. The jurisdiction assignment is a transcription of these
selected places and the boundary descriptions. Lean checks the resulting
four-place lookup, with no GIS boundary computation.

| GEOID | Census place and state | Representative latitude, longitude | Jurisdiction | IANA representative |
| --- | --- | --- | --- | --- |
| 1245000 | Miami city, FL | 25.775163, −80.208615 | Eastern | `America/New_York` |
| 1255925 | Pensacola city, FL | 30.440989, −87.191242 | Central | `America/Chicago` |
| 2360545 | Portland city, ME | 43.633157, −70.185305 | Eastern | `America/New_York` |
| 4159000 | Portland city, OR | 45.536951, −122.649971 | Pacific | `America/Los_Angeles` |

The statute and regulations assign US legal zones. The offset observation
uses the corresponding IANA records in the earlier table. In M72 the
country is fixed and the city/state keys are unique on these four rows.
The checked decoder only needs to round-trip keys supplied by this domain.
Uniqueness for arbitrary city/state strings or general geographic lookup
would require a broader registry or finer locality identifiers.

| Legal source | SHA-256 of linked version |
| --- | --- |
| [49 CFR §71.4][cfr-71-4] | `eb933787bf1afd2f8673951ff320315c5de131f484dcd6d8d1686972091a3d31` |
| [49 CFR §71.5][cfr-71-5] | `7dc00a206f18cc99c44a4b2517cc5c3723f1ea58696ba812c36e374ba0ded5e2` |
| [49 CFR §71.6][cfr-71-6] | `5c1d75ed5a3c92f5656b1f110ab2195e1727be747ea7c0b004867c88cb758ec6` |
| [49 CFR §71.9][cfr-71-9] | `7bee6e0aa90bc38e70da2c4c09850901156f6430ada1271dddc479ed41df1c9c` |
| [49 CFR §71.10][cfr-71-10] | `73a13ca9360912aaddaf96eba7f13320941ad1de696866be7b086b405705e8e8` |
| [15 USC §260a][usc-260a] | `2cabafec0a6fc2092aa37c5e2d25bcfbaf16cfad2b713a855ea3a26677d74ef9` |
| [15 USC §261][usc-261] | `4481b40256e6b84392e40364c1e40ebd496a72525f73274f8da73c21fb518922` |
| [15 USC §263][usc-263] | `78f4c545c38e3f6c27dc5f165d719a5ed729772726387c842d45127103077da2` |

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[inventory-pr]: https://github.com/hiloopai/silmaril-lean/pull/5569
[tz2025b]: https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
[tz2023b]: https://data.iana.org/time-zones/releases/tzdata2023b.tar.gz
[tz2023c]: https://data.iana.org/time-zones/releases/tzdata2023c.tar.gz
[posix-tz]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/tzset.html
[py-datetime]: https://docs.python.org/release/3.13.0/library/datetime.html#aware-and-naive-objects
[py-parse]: https://docs.python.org/release/3.13.0/library/datetime.html#datetime.datetime.fromisoformat
[py-convert]: https://docs.python.org/release/3.13.0/library/datetime.html#datetime.datetime.astimezone
[py-zoneinfo]: https://docs.python.org/release/3.13.0/library/zoneinfo.html#using-zoneinfo
[zone-tests]: ../../../Silmaril/Numeric/TimeZone/Tests.lean
[db-tests]: ../../../Silmaril/Numeric/TimeZone/Database/Tests.lean
[sa-act]: https://www.legislation.sa.gov.au/_legislation-documents/lz/c/a/public-holidays-act-2023/2026.09.09/2023.39.auth.pdf
[safework]: https://www.safework.sa.gov.au/resources/public-holidays
[cfr-71-4]: https://www.govinfo.gov/content/pkg/CFR-2024-title49-vol1/xml/CFR-2024-title49-vol1-sec71-4.xml
[cfr-71-5]: https://www.govinfo.gov/content/pkg/CFR-2024-title49-vol1/xml/CFR-2024-title49-vol1-sec71-5.xml
[cfr-71-6]: https://www.govinfo.gov/content/pkg/CFR-2024-title49-vol1/xml/CFR-2024-title49-vol1-sec71-6.xml
[cfr-71-9]: https://www.govinfo.gov/content/pkg/CFR-2024-title49-vol1/xml/CFR-2024-title49-vol1-sec71-9.xml
[cfr-71-10]: https://www.govinfo.gov/content/pkg/CFR-2024-title49-vol1/xml/CFR-2024-title49-vol1-sec71-10.xml
[usc-260a]: https://www.govinfo.gov/content/pkg/USCODE-2024-title15/html/USCODE-2024-title15-chap6-subchapIX-sec260a.htm
[usc-261]: https://www.govinfo.gov/content/pkg/USCODE-2024-title15/html/USCODE-2024-title15-chap6-subchapIX-sec261.htm
[usc-263]: https://www.govinfo.gov/content/pkg/USCODE-2024-title15/html/USCODE-2024-title15-chap6-subchapIX-sec263.htm
[gaz]: https://www2.census.gov/geo/docs/maps-data/data/gazetteer/2024_Gazetteer/2024_Gaz_place_national.zip
