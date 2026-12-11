# CBOR temporal tags

`Silmaril.Formats.Cbor.Temporal.Defs` interprets one outer tag over
`Cbor.Value`. `Temporal.decode` accepts one whole definite-length wire item
through the existing CBOR decoder, including non-preferred argument widths.
A wire item outside the value codec, such as a well-formed chunked text
string, gives `unsupportedWireEncoding`. A malformed item gives
`malformedWire`. The temporal check is independent of
`Cbor.Deterministic.check`, which uses a caller-supplied float rule and
leaves tag content unconstrained. RFC 8949 §4.2.2 leaves choices such as
integer versus integral float to the application profile. [RFC 8949 §§3.4, 4.1–2, 5.3.2](https://www.rfc-editor.org/rfc/rfc8949.html#section-3.4)

## Tag 0 parser contract

Use `Temporal.interpretRFC3339` or `Temporal.decodeRFC3339` to select the
project's `RFC3339.parseUppercase` parser. For a different parser profile,
supply a `String → Except ε α` to `Temporal.interpret` or `Temporal.decode`.
The adapter requires a text payload and strict UTF-8. Its spelling guard
requires ASCII and excludes lowercase `t`, lowercase `z` and the alternative
space separator. The callback checks the entire RFC 3339 `date-time` production,
including the required offset, calendar validity and its leap-second policy.
Date-only strings and IXDTF suffixes are outside this production. The callback
can report invalid text and valid but unsupported cases separately through
`ε`. The result carries the parsed value and the complete original spelling,
including the fraction and offset. The concrete parser admits leap labels for
separate validation. The nominal Parquet bridge rejects second 60 at projection.
[Datetime bridge](../databases/datetime-parquet-interop.md) · [RFC 8949 §3.4.1](https://www.rfc-editor.org/rfc/rfc8949.html#section-3.4.1) · [RFC 3339 §§5.6–8](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6) · [RFC 4287 §3.3](https://www.rfc-editor.org/rfc/rfc4287.html#section-3.3)

An instant bridge should use the parsed offset and explicit calendar and
leap-second policies. Retain the spelling or typed offset metadata when
the destination would erase it. RFC 9557 §2.2 updates the interpretation of
`Z` in RFC 3339 §4.3. Keeping the original `Z`, `+00:00` and `-00:00`
spellings leaves that interpretation available to the caller. [RFC 3339 §4.3](https://www.rfc-editor.org/rfc/rfc3339.html#section-4.3) · [RFC 9557 §2.2](https://www.rfc-editor.org/rfc/rfc9557.html#section-2.2)

## Tag 1 and exact conversion

`parseEpoch` accepts basic CBOR integers in `[-2^64, 2^64 - 1]` and
all finite binary16/32/64 values, including subnormals. The result is a
signed rational number of seconds. Nonnegative counts have the POSIX
interpretation. Negative counts retain the number and require an application
policy for civil time. Non-finites report `nonFinite` because RFC 8949
leaves their meaning to the application. Other payload types, including
nested bignums and decimal fractions, report `expectedNumber`. Both float
zeros denote zero seconds. Use the input `Cbor.Value` for the encoded width,
sign bit and payload bits. Manually constructed values with overflowing
arguments or unsupported float widths report representation errors. [RFC 8949 §§3.1, 3.3, 3.4.2](https://www.rfc-editor.org/rfc/rfc8949.html#section-3.4.2) · [POSIX Issue 7, 2018 edition, §4.16](https://pubs.opengroup.org/onlinepubs/9699919799/basedefs/V1_chap04.html#tag_04_16) · [IEEE Std 754-2019 §3.4 and Table 3.5](https://standards.ieee.org/ieee/754/6210/)

`EpochSeconds.exactNanoseconds?` returns an unbounded integer precisely when
`seconds * 10^9` is integral. An interop adapter can report precision loss
when it gets `none`, then use `Timestamp.Ticks .utcInstant .nanosecond` once
the application has selected the scale and pre-epoch policy. Use
`Ticks.toInt64` or `UnixRepresentation.WordFormat.encode` with exact conversion
to report destination range failures separately. In the reverse direction,
check the CBOR integer range or exact representability as a finite
binary16/32/64 fraction, and return a precision or range error at the chosen
destination. For example, one nanosecond is an exact decimal fraction of a
second with no exact binary floating-point representation. [Timestamp definitions](../../../Silmaril/Numeric/Timestamp/Defs.lean) · [Word format definitions](../../../Silmaril/Numeric/UnixRepresentation/Defs.lean)

## Coverage inventory

| Tags | Coverage and follow-up |
| --- | --- |
| 0, 1 | Tag 0 parser handoff and tag 1 exact finite epoch values. [RFC 8949 §§3.4.1–2](https://www.rfc-editor.org/rfc/rfc8949.html#section-3.4.1) |
| 100, 1004 | Follow-up for Gregorian date-only values. Tag 100 uses signed days from 1970-01-01 and can hand those days to the checked `DateInterop` adapters. Tag 1004 uses the distinct RFC 3339 `full-date` production. [RFC 8943 §§1, 2.1](https://www.rfc-editor.org/rfc/rfc8943.html#section-2.1) · [DateInterop definitions](../../../Silmaril/Formats/DateInterop/Defs.lean) |
| 1001 | Follow-up for extended time. Map key 1 can use `parseEpoch` for its base value. The map also needs distinct keys, exactly one base-time key, decimal/bigfloat base types, fractional additions, a timescale/epoch and supplementary properties. Unknown elective keys can be ignored under the RFC, while unknown unsigned base/critical keys require an error. Zone hints and clock quality can carry meaning independently of the base number. [RFC 9581 §3](https://www.rfc-editor.org/rfc/rfc9581.html#section-3) |
| 1002, 1003 | Follow-up for durations and periods. Tag 1002 uses the extended-time map shape for interval lengths. Tag 1003 uses an array with two endpoints or one endpoint and a duration. [RFC 9581 §§4–5](https://www.rfc-editor.org/rfc/rfc9581.html#section-4) |

These assignments are listed in the IANA CBOR Tags registry, revision
2026-11-25. The retrieved `tags.csv` has SHA-256
`f89f255d60610c6ea7b5f3a637cd461781f006e4b38e302373b8bf4d1a780f95`.
The normative RFC text editions and hashes are in
[`references.bib`](../../../references.bib). [IANA CBOR Tags](https://www.iana.org/assignments/cbor-tags/cbor-tags.xhtml#tags) · [Registry CSV](https://www.iana.org/assignments/cbor-tags/tags.csv)

## Checks

The theorem header states the signed integer laws, the exact IEEE value
and non-finite branch, the tag 0 success equivalence and the exact
integer-nanosecond equivalence. Wire examples come from RFC 8949 Appendix A
or are derived from the cited argument and field layouts. Text examples
also use RFC 3339 §5.8 and RFC 4287 §3.3. [Theorem header](../../../Silmaril/Formats/Cbor/Temporal/Thms.lean) · [Executable regression](../../../tests/formats/CborTemporal.lean) · [RFC 8949 Appendix A](https://www.rfc-editor.org/rfc/rfc8949.html#appendix-A)

```sh
lake build --wfail +Silmaril.Formats.Cbor.Temporal.Thms +Silmaril.Formats.Cbor.Deterministic.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/CborTemporal.lean
```
