# Bounded timezone database ingestion

Import `Silmaril.Formats.TZif.Database.Defs` to load caller-supplied
`(name, TZif bytes)` pairs and an IANA link excerpt on a single half-open
UTC interval `[start, stop)` in nominal Unix seconds. Each TZif file and the
UTF-8 link text have separate caller-supplied byte limits. The caller supplies
the association between each TZif payload and its key. `Database.load`
checks the entire input before returning a table. `Database.entry` gives
`some (.inl zone)` for a checked `NamedZone`, `some (.inr target)` for a
direct alias, and `none` for an unknown key. Lookups use exact, case-sensitive
strings without normalization or filesystem access.

## Formats and coverage

The loader delegates the binary checks to the [bounded TZif parser]. Its
profile accepts leap-free v2/v3 files, uses the signed 64-bit block, and skips
the compatibility payload by its checked layout. It rejects v1, v4, unknown
versions, nonzero reserved header bytes, leap records, and malformed footer
framing. RFC 9636 supersedes
RFC 8536 and adds v4, including truncated leap histories and expiration records
(a repeated final correction, when there are at least two leap records). It
also documents the `-00` designation for unspecified local time and explains
all-year negative DST with POSIX syntax even in v2. [RFC 9636 §§3.1–3.3,
6.1 and Appendix C] · [RFC 8536 §3.3.1]

The same selection feeds the old schedule and the named adapter.
`Database.namedZone_schedule` proves that a successful named conversion has
exactly the rules of the existing bounded schedule. With explicit transitions,
the final timestamp is an exclusive ceiling, regardless of the footer. Type
zero supplies the offset before the first transition, and the new offset
applies at each cut. Any `-00` type active on the requested interval causes
rejection, including before a start truncation marker. A transitionless file
admits a caller-bounded constant interval only with an empty footer and
specified type zero. Forward and inverse queries use this finite support,
including every covered candidate in a fold. [RFC 9636 §§3.2 and 6.1]

`Database.footer?` retains the exact payload octets between the two newlines
for each zone key. The intake checks framing and printable ASCII. POSIX
diagnostics and evaluation are outside the profile, including checking
consistency with the final explicit type. Even a fixed-offset tail such as
`UTC0` cannot supply coverage in this profile. Unsupported forms include
quoted designations, signed and subhour offsets (POSIX offsets are added to
local time to obtain UTC), default DST rules, `Jn`, `n`, `Mm.n.d` date rules,
and signed or extended transition hours. RFC 9636 reserves the signed
`-167..167` transition-hour extension for v3 and later even though POSIX
Issue 8 permits those hours in its expanded TZ format. [RFC 9636 §3.3] ·
[POSIX.1-2017 §8.3] · [POSIX.1-2024 §8.3]

The source subset is full-spelling `Link TARGET LINK-NAME` records with
ASCII spaces and tabs between fields, LF lines, blank lines, and `#`
comments. Nonempty slash-separated name components use ASCII letters,
digits, underscores, plus signs, hyphens, or periods, excluding `.` and
`..`. Abbreviated keywords, quoted fields and other whitespace in records
are outside the subset. Duplicate keys, aliases shadowing zones, and targets
other than loaded zones are rejected, so chains and cycles are outside the
profile. Supply a links-only excerpt for the loaded zones. The loader rejects
`Zone`, continuation, `Rule`, `Leap` and `Expires` lines. Source zones,
year ranges (`only`, `max`, year numbers), day selectors (`lastSun`,
`Sun>=8`, `Sun<=25`, numeric days), `UNTIL` boundaries, and source
transition times (fractional or signed hours, hours at or beyond 24, and
wall, standard, or UTC suffixes) are compiled upstream by `zic`.
[IANA 2025b zic(8)] · [IANA 2025b backward]

## Numeric database seam

An application with the Numeric database API can pass the entries directly
through its constructors.

```lean
module

import Silmaril.Formats.TZif.Database.Defs
import Silmaril.Numeric.TimeZone.Database.Defs

def numericDatabase (source : Silmaril.Formats.TZif.Database) :
    Silmaril.Numeric.TimeZone.Database :=
  Silmaril.Numeric.TimeZone.Database.mk fun key =>
    (source.entry key).map fun
      | .inl zone => Silmaril.Numeric.TimeZone.DatabaseEntry.zone zone
      | .inr target => Silmaril.Numeric.TimeZone.DatabaseEntry.alias target
```

## Reproduce the fixture and checks

The fixtures are a 194-byte slim `America/New_York` TZif file built with IANA
tzcode and tzdata **2025b**, and the verbatim `US/Eastern` link row from
`backward`. Both derive from IANA public-domain data. The compiler clips the
start to 2024-01-01 UTC and emits redundant explicit transitions through
calendar year 2025 while retaining the original POSIX tail.
The regression loads calendar year 2024, checks both real offset cuts, the
2024-03-10 02:30 wall-time gap and both preimages of the 2024-11-03 01:30 fold.
It also checks lookup, exact footer bytes, link errors and unsupported
intervals at both clipping boundaries.

Run the following from the repository root with a C compiler, Make, curl and
GNU coreutils.

```sh
repo=$PWD
work=$(mktemp -d)
(
  set -eu
  cd "$work"
  curl -fsSLO https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz
  curl -fsSLO https://data.iana.org/time-zones/releases/tzcode2025b.tar.gz
  sha256sum -c <<'EOF'
11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474  tzdata2025b.tar.gz
05f8fedb3525ee70d49c87d3fae78a8a0dbae4fe87aa565c65cda9948ae135ec  tzcode2025b.tar.gz
EOF
  tar -xzf tzdata2025b.tar.gz
  tar -xzf tzcode2025b.tar.gz
  make zic
  ./zic -b slim -r @1704067200 -R @1767225600 -d out \
    africa antarctica asia australasia europe northamerica southamerica etcetera factory backward
  cp out/America/New_York New_York.tzif
  awk '$1 == "Link" && $3 == "US/Eastern"' backward > backward.links
  sha256sum -c <<'EOF'
34120d6ca0146b0a27c598c0ae8f290cfa2149620f5e8f6f92ad24ac37a305c1  New_York.tzif
a86d6762c94a6bdf3b8fe96b23f989696a36dadb944debfd0efb281add7503d2  backward.links
EOF
  cmp New_York.tzif "$repo/tests/formats/tzif/database/New_York.tzif"
  cmp backward.links "$repo/tests/formats/tzif/database/backward.links"
)
lake build --wfail +Silmaril.Formats.TZif.Thms +Silmaril.Formats.TZif.Database.Thms +Silmaril.Data.IncludeBytes
lake env lean -DautoImplicit=false -DwarningAsError=true tests/formats/tzif/database/Regression.lean
make check CHECK_TARGETS='+Silmaril.Formats.TZif.Thms +Silmaril.Formats.TZif.Database.Thms'
```

[bounded TZif parser]: tzif.md
[RFC 9636 §§3.1–3.3, 6.1 and Appendix C]: https://www.rfc-editor.org/rfc/rfc9636.html#appendix-C
[RFC 9636 §§3.2 and 6.1]: https://www.rfc-editor.org/rfc/rfc9636.html#section-6.1
[RFC 9636 §3.3]: https://www.rfc-editor.org/rfc/rfc9636.html#section-3.3
[RFC 8536 §3.3.1]: https://www.rfc-editor.org/rfc/rfc8536.html#section-3.3.1
[POSIX.1-2017 §8.3]: https://pubs.opengroup.org/onlinepubs/9699919799/basedefs/V1_chap08.html#tag_08_03
[POSIX.1-2024 §8.3]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap08.html#tag_08_03
[IANA 2025b zic(8)]: https://github.com/eggert/tz/blob/7e1145bfdb9630c127841dc8ce808a937a300938/zic.8
[IANA 2025b backward]: https://github.com/eggert/tz/blob/7e1145bfdb9630c127841dc8ce808a937a300938/backward
