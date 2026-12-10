# Amazon Ion timestamps

`Silmaril.Formats.IonTimestamp.Thms` exposes the model, bare literal readers
and their correctness statements. A timestamp value is either the typed null
or a validated UTC coordinate with its Ion precision and local offset. The
topic shares Gregorian dates and nominal Unix ticks with `Numeric`.

## Sources

The governing snapshot of [amazon-ion/ion-docs][docs] is
`f86ae79c909abff003ff2dcc0d93e9e0885146cb`. Read the
[published data model and text timestamp section][published], its [pinned
source][text], the [Ion 1.0 grammar][grammar] and the [Ion 1.0 binary
timestamp section][binary]. For 1.1 use the [timestamp chapter][timestamp11],
[opcode table][opcodes], [FlexUInt][flex], [FixedUInt][fixed] and
[text timestamp section][text11] from the same revision.

The [Ion 1.1 introduction][intro] calls the book a working draft. The [2025
comment-period announcement][comment] describes the next steps after comments
closed. Ion Rust's [removal of its experimental 1.1 implementation][removal]
also matters when comparing fixtures. Its [historical test vectors][rust]
(`42620ed548e79ed9427052d6eabc7efbe0da3184`) use `F8` for long
timestamps and the opposite single-bit UTC/unknown convention in several
vectors. The linked draft table and diagrams govern this decoder. Their long
opcode is `F7`, and a one in the single-bit form means UTC.

The regression module transcribes selected published examples and timestamp
vectors from [amazon-ion/ion-tests][tests] at
`8f1c1d6853a70d87004ed21555da1a11ec6d796b`. These include
`good/timestamp/`, `good/equivs/timestampFractions.10n`,
`good/equivs/timestampSuperfluousOffset.10n`, `good/nullTimestamp.10n`,
and `bad/timestamp/` under `iontestdata`. Binary vectors exercise the
contained bare values after stripping any BVM and outer container. Additional
vectors exercise every 1.1 short opcode and all long precision layouts.

## Model and adapters

`Detail` represents year, month, day, minute, second, and fractional-second
precision. Each constructor carries the fields present at that precision.
Time-bearing details have an unknown or signed-minute known offset. The
unknown offset convention says that the UTC clock is known even when the
difference from the original local clock is unknown. The local offset is
implicitly unknown for year, month and day precision.

The decimal fraction is an unsigned integer coefficient and its positive
scale. For example, `.00100` is coefficient 100 at scale 5. The value is
`coefficient × 10^(-scale)` and the scale gives the width of the digit
string, including leading and trailing zeroes. The parser uses an unbounded
scale and tests fraction bounds using the coefficient's integer decimal
logarithm. It does not allocate a power of ten proportional to a wire scale
when validating it.

`Timestamp` validates the Gregorian date, year 1–9999, hours 0–23, minutes
and seconds 0–59, offsets from -23:59 to +23:59, and the fraction bounds.
Local readings are validated before shifting by the negative offset, then
the UTC date is validated. `toLocal?` projects UTC back to a local calendar
reading when the resulting local year fits. In particular, a 1.0 binary
value can carry a representable UTC year and an offset whose corresponding
local year is outside the text grammar.
The published text describes the earliest instant as January 1 of year 1.
Near the year endpoints, current libraries differ on which coordinate gets
the range check. [Ion Java][java-range] checks the UTC year when applying
a text offset, while [Ion Rust][rust-range] permits a local value that
crosses the UTC boundary for comparison and checks the localized year
when decoding binary. This topic applies the text grammar to local fields
and the instant bound to UTC. The local format's boundary remains explicit
in the projection.

`Value.Equivalent` is equality of normalized values. This retains the
precision and offset even when the nominal UTC instants coincide. The
`Timestamp.instant?` projection uses January, the first day or midnight
for the corresponding omitted fields, as in the text examples. It uses
zero seconds or zero fraction for omitted sub-minute fields.
`Instant.compare` orders these coordinates chronologically. Ion
leaves value ordering beyond equivalence open, including how precision
and offset would break ties. See [ion-docs #145][ordering].

`Timestamp.toUnix?` projects to `Numeric.Timestamp.Ticks .utcInstant
.nanosecond` on nominal uniform days, keeping the source Ion value alongside
the ticks. Unknown-offset metadata, coarse precision, and exact decimal
precision remain available on the projection. A fraction with subnanosecond
digits succeeds only if it has an exact integer-nanosecond value. Physical
clock conventions are outside this projection.

## Text

Both versions use the same standalone timestamp literal grammar.

```text
timestamp = "null.timestamp" | YYYY "T" | YYYY "-" MM "T" | date ["T" [time]]
date      = YYYY "-" MM "-" DD
time      = hh ":" mm [":" ss ["." digit+]] offset
offset    = "Z" | ("+" | "-") hh ":" mm
digit     = "0" through "9"
```

Each letter in a numeric field stands for one ASCII digit. The calendar and
clock checks follow the grammar, and negative zero offset denotes unknown.
`Text.parse?` consumes the whole string. `Text.parsePrefix?` starts at the
literal and leaves EOF or a numeric stop character's suffix to the caller.
It uses the prose specification's stopper list, including whitespace and
punctuation. An adjacent slash is rejected by that list. Whether a comment
can itself terminate a numeric token remains open in [ion-docs #314][stopper].
The caller handles annotations, comments, leading whitespace, and stream
syntax.

## Binary

`Binary.parse?` consumes one complete bare timestamp and `parsePrefix?`
returns a timestamp with its untouched suffix. The caller supplies the
version in scope. `readVersionMarker?` consumes a recognized BVM at a
boundary, and a stream reader can switch versions there. The caller handles
container boundaries, annotations, NOPs, and Ion 1.1 expressions (including
the tagless macro context). `readWirePrefix?` captures the exact bytes of
the bounded frame before semantic validation.

### Ion 1.0

The high nibble is 6. For a nonnull timestamp, the low nibble is a body
length 2–13, or E followed by the VarUInt length of a body of at least 14
bytes, following the generic type-descriptor rule. Low nibble F denotes
`null.timestamp`. The bounded body starts with a VarInt offset and VarUInt
year. It then contains a prefix of the optional month, day, hour-and-minute
pair, second and decimal fraction. Binary date and clock fields denote UTC.

VarUInt and VarInt use big-endian base-128 payload groups with bit 7 set on
the last byte. VarInt reserves bit 6 in the first byte for its sign.
The decoder accepts padded groups, retaining their spelling in `Wire`.
The offset's negative zero means unknown. The mandatory offset is ignored
at coarse precision in the semantic value, following
`timestampSuperfluousOffset.10n`. The 1.0 prose leaves coarse known offsets
underspecified in [ion-docs #91][coarse], and the raw body retains them.

The fraction has a VarInt exponent and a big-endian sign-magnitude Int
coefficient occupying the remainder. Its sign bit is bit 7 of the first
coefficient byte, distinct from the VarInt sign bit. An empty coefficient
means zero. Any zero coefficient at a nonnegative exponent normalizes to
second precision. A negative exponent gives the scale. Positive and
negative zero coefficients normalize to the same fractional value at that
scale. The raw body retains each spelling.

### Ion 1.1 snapshot

The binary fields are local clock fields, with the unknown-offset convention
above. The short form covers every opcode from `80` to `8C`. Its
little-endian packed word starts with the 7-bit year biased by 1970, then
4-bit month, 5-bit day, 5-bit hour and 6-bit minute, through the selected
precision. Time-bearing variants have either a one-bit offset or a
seven-bit quarter-hour code, then a six-bit second when present. The
fraction widths are 10, 20 and 30 bits for scales 3, 6 and 9. The reader
ignores unused bits as specified. `8F 05` denotes the typed null.

The long form starts with `F7` and a FlexUInt body length. FlexUInt and
FixedUInt are little-endian. A FlexUInt of *n* bytes has *n* − 1 low zero
bits, then a one and then its magnitude. The length gives year (2 bytes),
month or day (3), minute (6), second (7), or fraction (8+). At length 3,
day zero marks month precision. The packed fields have widths 14, 4, 5,
5, 6, 12 and 6 for year through second, with the 12-bit offset immediately
before seconds. A fraction follows the seven-byte word as a FlexUInt
scale and a little-endian FixedUInt coefficient occupying the remainder.

The draft has several open or underspecified points. The choices below
provide explicit reader behavior for the pinned snapshot.

- The first short-form paragraph says `0x8_` but the opcode table limits
  timestamps to `0x80–0x8C`. The opcode table governs dispatch. For the
  seven-bit offset, the prose gives one global unknown code (127), while
  the rows say “known offset” and only the minute row explicitly mentions
  this alternative. The reader applies the global sentinel rule to each
  of the five seven-bit forms. It also accepts known UTC in these forms.
  Codes 0–112 encode -14:00 to +14:00 and 113–126 are outside this range.
- The long offset bias of -1440 is a coding origin. With the shared data
  model and the text grammar's offset limits, codes 1–2879 denote known
  offsets, 4095 denotes unknown, and values between them or code zero
  do not describe a valid Ion offset in this profile.
- The long fraction text first says `[0,1)` and then lists only `> 1`
  as invalid. The former gives the semantic bound, so equality to 1
  is rejected. Scale 0 is separately rejected even for a zero coefficient.
- The draft's “minimum number of bytes” wording specifies the packed
  precision lengths, but is not explicit about rejecting nonminimal
  FlexUInt widths or padded FixedUInt coefficients on read. The reader
  accepts padding satisfying the integer layouts and ignores bits above
  the defined long fields. It interprets an empty unsigned coefficient
  as zero, consistent with the historical reader's FixedUInt behavior.
  Compact spellings use the shortest available form and primitive widths
  with zeroed unused bits. Those choices are not imposed as parse guards.

The upstream [timestamp layout discussion][rework] and [fraction discussion][scale]
remain open. Selecting `.v1_1` selects the pinned snapshot behavior.

## Proof and regression surface

The grammar has an executable runner and a separate inductive interpretation
in terms of bounded chunks, lookahead, maximal runs, and suffix composition.
The exact and prefix parsers are sound and complete against the resulting
`Text.Parses` and `Binary.Parses` relations, with separate body validation
and decimal normalization rules. The packed-field numbering is shared
by the executable decoder and the relations. The regression vectors
independently check it against the sources above.

The binary framing theorem reconstructs the entire input from the captured
wire and suffix. Calendar normalization preserves precision, offset, seconds and
fraction while shifting the epoch minute by the original signed offset.
Fractional ordering agrees with comparison at a common denominator.
The tick projection has an exact integer cross-multiplication specification
and preserves the source value. The round trip is for captured wire
bytes. The topic has no canonical encoder.

```sh
lake build --wfail +Silmaril.Formats.IonTimestamp.Thms +Silmaril.Formats.IonTimestamp.Tests
make check CHECK_TARGETS='+Silmaril.Formats.IonTimestamp.Tests'
```

[docs]: https://github.com/amazon-ion/ion-docs/tree/f86ae79c909abff003ff2dcc0d93e9e0885146cb
[published]: https://amazon-ion.github.io/ion-docs/docs/spec.html#timestamp
[text]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/docs/spec.md#timestamps-timestamp
[grammar]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/grammar/IonText.g4.txt#L267
[binary]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/docs/binary.md#0x6-timestamp
[timestamp11]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/binary/values/timestamp.md
[opcodes]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/binary/opcodes.md
[flex]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/binary/primitives/flex_uint.md
[fixed]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/binary/primitives/fixed_uint.md
[text11]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/text/values.md#timestamps
[intro]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_books/ion-1-1/src/introduction.md
[comment]: https://github.com/amazon-ion/ion-docs/blob/f86ae79c909abff003ff2dcc0d93e9e0885146cb/_posts/2025-03-12-ion-1_1-final-comment-period-closed.md
[removal]: https://github.com/amazon-ion/ion-rust/pull/1056
[rust]: https://github.com/amazon-ion/ion-rust/blob/42620ed548e79ed9427052d6eabc7efbe0da3184/src/lazy/binary/raw/v1_1/reader.rs#L486
[tests]: https://github.com/amazon-ion/ion-tests/tree/8f1c1d6853a70d87004ed21555da1a11ec6d796b/iontestdata
[ordering]: https://github.com/amazon-ion/ion-docs/issues/145
[stopper]: https://github.com/amazon-ion/ion-docs/issues/314
[coarse]: https://github.com/amazon-ion/ion-docs/issues/91
[rework]: https://github.com/amazon-ion/ion-docs/issues/220
[scale]: https://github.com/amazon-ion/ion-docs/issues/221
[java-range]: https://github.com/amazon-ion/ion-java/blob/0c24906cd35a28054f1cf916d91ef0a8299dfee6/src/main/java/com/amazon/ion/Timestamp.java#L266
[rust-range]: https://github.com/amazon-ion/ion-rust/blob/e702d697ee0e199c1bea65ec27498000685928fd/src/types/timestamp.rs#L2245
