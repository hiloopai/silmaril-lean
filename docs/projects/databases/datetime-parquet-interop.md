# Datetime projections to Parquet scalars

`Formats.DatetimeInterop` projects admitted profile values onto an unbounded
signed nanosecond count from 1970-01-01T00:00:00Z, using uniform 86,400-second
days. This is the nominal Unix coordinate identified by
`Ticks .utcInstant .nanosecond`. The projection retains its typed source
value, and the Parquet payload carries only the coordinate at the selected
unit. Save the source separately whenever spelling, offset or source precision
must survive storage. The laws concern nominal coordinates and leave physical
time, leap adjustments and time-scale alignment outside this profile.
[Datetime contract](../numerics/datetime-architecture.md) · [Bridge definitions](../../../Silmaril/Formats/DatetimeInterop/Defs.lean)

## Admitted source values

| Source | Projection and retained information |
| --- | --- |
| RFC 3339 and CBOR tag 0 | Use the checked Gregorian date and parsed UTC minute. A fraction denotes its decimal coefficient divided by the written power of ten. Multiplying by a billion must give a whole nanosecond count, so extra trailing zeros are allowed. Second 60 is refused at projection. The source retains its written fraction and offset. Under the original RFC 3339 §4.3 semantics, `-00:00` gives UTC fields with an unknown local offset. CBOR additionally retains the whole original spelling. |
| CBOR tag 1 | Decode basic integers and finite binary floating-point payloads to exact rational seconds. Require that the rational times a billion be integral. This profile chooses the signed nominal Unix extension before 1970, where RFC 8949 leaves the civil-time convention to the application. Keep the wire item separately to retain width, signed zero and encoding choices. |
| MessagePack | Use the exact sum of signed seconds times a billion and the normalized nonnegative nanosecond field. MessagePack framing and width policy are handled by its timestamp codec. |
| HTTP-date and mail | Reuse the profile's checked ordinary-second projection. Resolve any obsolete HTTP form under the caller's HTTP profile first and keep the original syntax separately when needed. Mail requires an explicit second, retains its parsed zone, and treats `-0000` as UTC fields with an unknown local offset. |

[RFC 3339 §§4.3, 5.6–7](https://www.rfc-editor.org/rfc/rfc3339.html#section-4.3) · [CBOR temporal tags](../formats/cbor-temporal-tags.md) · [MessagePack timestamps](../numerics/messagepack-timestamp.md) · [HTTP and mail dates](../numerics/http-mail-dates.md)

Use `Cbor.Temporal.decodeRFC3339` for one complete definite-length CBOR item.
Tag 0 uses strict UTF-8, the Atom spelling guard and the whole-input
`RFC3339.parseUppercase`. A parsed second-60 label is a candidate that a
caller can validate with its own leap policy. The ordinary-second Parquet
projection rejects every such label. Wire/parser errors, subnanosecond
projection errors, target alignment errors and range errors occur at their
respective stages. [CBOR decoder](../../../Silmaril/Formats/Cbor/Temporal/Defs.lean)

## TIMESTAMP and DATE

The TIMESTAMP bridge fixes `isAdjustedToUTC = true` and accepts a choice of
millis, micros or nanos. The selected grid is checked before the INT64 range.
The exact representability theorem requires divisibility by the unit's number
of nanoseconds and a quotient between the inclusive signed endpoints.
Successful encoding followed by decoding recovers the original nanosecond
coordinate. [TIMESTAMP laws](../../../Silmaril/Formats/DatetimeInterop/Thms.lean)

Parquet DATE uses a signed INT32 epoch day. Week and ordinal adapters check the
Gregorian epoch day before narrowing to INT32. Their success laws identify the
decoded epoch day with the source's checked projection. For example,
ISO week date `2015-W53-7`, ordinal date `2016-003` and Gregorian date
`2016-01-03` all give epoch day 16803. [DATE laws](../../../Silmaril/Formats/DateInterop/Thms.lean) · [ISO extended date text](../../../Silmaril/Formats/ISO8601/Date/Defs.lean)

```sh
make datetime-interop-check
```

The executable check composes the wire and text codecs with the scalar
adapters. Parquet footer/page admission, file writing and legacy INT96 are
outside this bridge. [Integration fixtures](../../../tests/formats/DatetimeInterop.lean)
