# MessagePack timestamp extension

[`Defs.lean`](../../../Silmaril/Formats/MessagePack/Defs.lean) defines a codec for one complete
MessagePack extension of type −1. `Timestamp` carries a signed 64-bit second and a
nanosecond offset in `[0, 10⁹)`. This is the full timestamp96 domain.

| Payload | Fields in wire order (big-endian) | Shortest frame header | Total bytes |
| --- | --- | --- | --- |
| timestamp32 | unsigned 32-bit seconds, with zero fractional offset | `d6 ff` | 6 |
| timestamp64 | one 64-bit word with 30 high nanosecond bits and 34 low unsigned second bits | `d7 ff` | 10 |
| timestamp96 | unsigned 32-bit nanoseconds followed by signed two's-complement 64-bit seconds | `c7 0c ff` | 15 |

`encode` follows the specification's recommendation to use the shortest representation. It
chooses timestamp32 for nonnegative seconds below 2³² with zero nanoseconds, timestamp64 for
the remaining nonnegative seconds below 2³⁴, and timestamp96 otherwise. `decode` follows the
specification's length-based deserialization pseudocode after reading the extension frame.
It accepts wider payloads and `ext 8`, `ext 16`, or `ext 32` headers for any of the three valid
payload lengths. Re-encoding such a value emits the canonical representation.

A missing or incomplete header or a non-extension tag returns `.invalidHeader`. After a complete
header, the decoder checks the type byte (`ff`), then the declared payload width (4, 8, or 12),
then the exact payload length and nanosecond range. Truncated and trailing payloads both return
`.payloadLengthMismatch` once the header, type and width are valid. The interface consumes a
whole octet list and covers only the timestamp extension.

## Timeline and bridge hooks

The wire counts Unix/POSIX-like seconds from `1970-01-01 00:00:00 UTC`. The integer second is
the floor of the epoch-relative offset. For example, `(−1, 500000000)` is half a second before
the epoch. The wire has no leap-second representation, time-scale tag, zone or calendar field,
or lexical precision. The payload width indicates field capacity.

- `Timestamp.epochNanoseconds` gives the exact integer offset `seconds * 10⁹ + nanoseconds`.
  A bridge to [`Numeric.Timestamp`](../../../Silmaril/Numeric/Timestamp/Defs.lean) can put this in
  `Ticks .utcInstant .nanosecond` under the same Unix interpretation. In the reverse direction,
  take the exact nanosecond denotation of Unix ticks, split it using Euclidean quotient and
  remainder by `10⁹`, and pass the parts to `Timestamp.ofParts?` for the signed-second range check.
- A bridge to modern Parquet `INT64 TIMESTAMP` can use
  [`ColumnarTimestamp.Parquet.Metadata`](../../../Silmaril/Formats/ColumnarTimestamp/Defs.lean)
  with `isAdjustedToUTC = true`. The destination unit must be supplied explicitly. Use the
  existing exact conversion to reject precision loss and signed-64 overflow. A local Parquet
  reading requires an independently supplied interpretation before it can become a Unix instant.

The shared adapters, legacy Parquet INT96, timezone and leap-scale conversions, and runtime clock
APIs are outside this codec's scope.

## Proofs and regression

[`Thms.lean`](../../../Silmaril/Formats/MessagePack/Thms.lean) exposes the laws for the wire codec.

- `decode_encode value` proves `decode (encode value) = .ok value` on the full normalized domain.
- `canonicalWidth_spec value` proves that the selected width represents the value and minimizes
  frame bytes among the widths that represent it.
- `encode_length value` equates the actual encoded byte count to the selected width's frame size.
- `encode_length_le_of_decode h` proves that the canonical encoding is at least as short as every
  byte sequence that decodes successfully to the same timestamp, including alternate framing.

The [native regression](../../../tools/messagepack-timestamp/MessagePackTimestampRegression.lean)
uses literal vectors derived from the pinned specification's width and framing rules. To reproduce
the bytes, write the unsigned second as four big-endian octets for timestamp32. For timestamp64
write `nanoseconds * 2³⁴ + seconds` as eight big-endian octets. For timestamp96 write the
four-octet nanosecond field followed by `seconds mod 2⁶⁴` as eight big-endian octets. Prefix each
payload using the table above. The alternate frames reuse the three payload widths with a variable
header, and the invalid vectors perturb the type, length, framing or nanosecond fields. The suite
checks the epoch, both unsigned cutoffs, both signed endpoints, fractional cases, strict framing,
and canonicalization of accepted alternate frames.

```sh
lake build --wfail +Silmaril.Formats.MessagePack.Thms messagepack-timestamp-regression
.lake/build/bin/messagepack-timestamp-regression
```

## Sources

- Sadayuki Furuhashi and MessagePack contributors, *MessagePack specification*, commit
  `8aa09e2a6a9180a49fc62ecfefe149f063cc5e4b`. The raw `spec.md` has SHA-256
  `e185302236e4674cf59e0e47c362751d32ab143d8203fa779c1bf5a72314eb81`.
  [Ext format family](https://github.com/msgpack/msgpack/blob/8aa09e2a6a9180a49fc62ecfefe149f063cc5e4b/spec.md#ext-format-family) ·
  [Timestamp extension type](https://github.com/msgpack/msgpack/blob/8aa09e2a6a9180a49fc62ecfefe149f063cc5e4b/spec.md#timestamp-extension-type) ·
  [Serialization recommendation](https://github.com/msgpack/msgpack/blob/8aa09e2a6a9180a49fc62ecfefe149f063cc5e4b/spec.md#serialization-type-to-format-conversion)
- IEEE Std 1003.1-2024 (POSIX.1-2024), Base Definitions §4.19, for the Unix epoch and uniform
  86,400-second day. MessagePack supplies the signed pre-epoch representation.
  [Seconds Since the Epoch](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19)
- Apache Parquet Format 2.14.0, commit `04d56f291ff963e98bc37ab8100e2fc133ff583c`, for the
  bridge target. The raw `LogicalTypes.md` has SHA-256
  `93c93aab76af82522609603950f2ed582dba96177c7c225e3cc2372e7b8e540e`.
  [TIMESTAMP instant and local semantics](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#timestamp)
