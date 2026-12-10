# Datetime interoperability contract

Build new datetime profiles against the existing civil dates, typed ticks,
clock conventions and format descriptors. Add a bridge at the boundary where two
profiles meet. A bridge states its source and target observations, domain,
context, and failure behavior. The existing API is the handoff for parallel
work. This contract adds no shared Lean definitions.

## Module ownership and imports

Paths in the table refer to public API headers under `Silmaril/`. Implementations
reuse `Defs` and proofs use `Thms` for other topics’ laws. The arrows indicate
which direction the relevant imports run, from client to dependency.

| Owner | Existing API and observation | Datetime dependencies |
| --- | --- | --- |
| [`Numeric.Gregorian`](../../../Silmaril/Numeric/Gregorian/Thms.lean) | `CivilDate.Valid`, `toEpochDay?`, `ofEpochDay` give exact proleptic Gregorian dates with signed epoch day zero on 1970-01-01. `ISODate` adds ordinal and week-date coordinates. `Month` gives a half-open civil day interval for a validated `CivilMonth`. | Gregorian extensions → Gregorian |
| [`Numeric.Timestamp`](../../../Silmaril/Numeric/Timestamp/Thms.lean) | `Ticks kind unit` pairs an unbounded signed count with `.localReading` or `.utcInstant` and seconds, milliseconds, microseconds, or nanoseconds. `denote` gives exact nanosecond counts. `rescale` checks the grid and `toInt64` separately checks the signed range. | No datetime imports |
| [`Numeric.TimeZone`](../../../Silmaril/Numeric/TimeZone/Thms.lean) and [`TimeZone.Named`](../../../Silmaril/Numeric/TimeZone/Named/Thms.lean) | `Offset`, `CivilReading`, `Rules`, and `Schedule` give fixed offsets and half-open transition support on nominal Unix time. `Rules.candidates` enumerates all matching instant ticks and `resolve?` applies an explicit selection policy. `NamedZone` checks supplied whole-second rows and `LocalResolution` retains every candidate. | Named → TimeZone → Gregorian, Timestamp |
| [`Numeric.UnixClock`](../../../Silmaril/Numeric/UnixClock/Thms.lean) | `Convention` relates supported physical instants to nominal readings through `forward` and `fiber`. `Resolver` chooses a fiber member under a stated domain. `Schedule` handles signed leap adjustments and UTC labels, including a pinned IERS support interval. `worstError` observes the discrepancy between conventions at the same physical instant. | Gregorian, Timestamp |
| [`Numeric.UnixProfiles`](../../../Silmaril/Numeric/UnixProfiles/Thms.lean) and [`UnixProfiles.Integration`](../../../Silmaril/Numeric/UnixProfiles/Integration/Thms.lean) | One-event Google, Java, and Linux profile models and comparison bounds. Integration supplies schedule and convention maps with sharp/smear agreement and discrepancy laws under their hypotheses. | Integration → UnixProfiles, UnixClock |
| [`Numeric.UnixRepresentation`](../../../Silmaril/Numeric/UnixRepresentation/Thms.lean) and [`Binary64`](../../../Silmaril/Numeric/UnixRepresentation/Binary64/Thms.lean) | Exact, floor, and truncation policies for word/grid conversion, signed and unsigned word bounds, normalized `Timespec`, and civil-field projections. Binary64 gives exact finite denotation, nearest-even laws, nonfinite rejection, and half-ULP bounds on successful encodes. | Representation → Gregorian, Timestamp |
| [`Numeric.UnixInterop`](../../../Silmaril/Numeric/UnixInterop/Thms.lean) | `exactNanoseconds?` checks the real-to-tick grid, `readWall?` and `readCivil?` use the selected clock and zone, and `physicalCandidates` composes the zone relation with the clock fibers. The theorem header already combines clock and numeric representation error. | UnixInterop → UnixClock, TimeZone. Error laws also use UnixRepresentation. |
| [`Formats.DateInterop`](../../../Silmaril/Formats/DateInterop/Thms.lean) and [`Conversion`](../../../Silmaril/Formats/DateInterop/Conversion/Thms.lean) | Arrow Date32 and Parquet DATE share the signed Int32 epoch-day projection. Arrow Date64 is a signed Int64 millisecond field with a whole-day requirement. `Date32.widen` is total, and `Date64.narrow?` checks a whole day and Int32 range. | Conversion → DateInterop → Gregorian, UnixRepresentation |
| [`Formats.ColumnarTimestamp`](../../../Silmaril/Formats/ColumnarTimestamp/Thms.lean) and [`Wire`](../../../Silmaril/Formats/ColumnarTimestamp/Wire/Thms.lean) | Arrow and Parquet descriptors select a tick unit and kind. Absent or empty Arrow timezone selects a local reading, and a nonempty annotation selects nominal instant ticks while retaining the annotation. Parquet uses `isAdjustedToUTC`. Same-kind conversion preserves the denoted coordinate. `LocalDateTime` projects local ticks onto Gregorian fields. `Wire` binds metadata and payload slices separately from these scalar semantics. | Wire → ColumnarTimestamp → Gregorian, Timestamp |
| [`Formats.ISO8601`](../../../Silmaril/Formats/ISO8601/Thms.lean) | A restricted complete calendar datetime profile parses a known explicit offset and exact fractions through nanoseconds. `OffsetDateTime.utcTicks` projects to the nominal instant coordinate. `UTCText` renders the supported UTC profile. `Date` and `Month` own the separate complete-date and reduced month text profiles. | Gregorian, Timestamp, decimal helpers. Date and Month use their Gregorian subtopics. |
| [`Formats.TZif`](../../../Silmaril/Formats/TZif/Thms.lean) | A bounded v2/v3 reader for explicit 64-bit transition blocks with zero leap counts. `Block.toSchedule?` checks the requested supported interval and rejects unspecified local types (`-00`). The framed POSIX footer is opaque. | TimeZone, byte helpers |
| [`Formats.Parquet.Date`](../../../Silmaril/Formats/Parquet/Date/Thms.lean) | DATE annotation and checked INT32 row-group binding give ordered nullable slots, with Date32 and civil projections. | DateInterop and Parquet schema, scan, and snapshot headers |
| [`Formats.Parquet.Timestamp`](../../../Silmaril/Formats/Parquet/Timestamp/Thms.lean) | The checked INT64 leaf's `Descriptor` is `ColumnarTimestamp.Parquet.Metadata`. The modern annotation owns the kind when present. Converted-only millis/micros require explicit admission and denote nominal instant ticks. Leaf/events and IPC adapters own their row layout and file profiles. | ColumnarTimestamp.Wire and Parquet footer/leaf headers |
| [`Formats.Parquet.Int96`](../../../Silmaril/Formats/Parquet/Int96/Thms.lean) | Legacy payloads have a signed Julian day field and a bounded nanosecond-of-day field. `Payload.toTicks` takes a caller-supplied UTC or local proleptic `Policy`. The epoch-day shift is 2,440,588. Date rebasing is a distinct writer-profile decision. | Gregorian, Timestamp, byte helpers |

`Numeric` owns pure coordinate, calendar, zone-rule, clock, and representation
semantics. `Formats` owns profile admission, wire and text representations,
and the mapping from admitted values to those semantics. `Formats` may depend
on `Numeric`, and both may depend on `Prelude` and `Semantics`. Where
science-specific time scales or accuracy models are needed, `Science` has a
dependency on `Numeric` and `Prelude`. `Languages` can model language-facing
APIs over `Numeric` and `Formats`. Integrations involving several regions
belong with a consumer whose declared dependencies cover them.
[Region dependencies](../../../regions.toml) · [Module layout](../../design.md)

### Institution boundary

For a client with multiple formal profiles, the existing `Room` and `Corridor`
API gives sentences, model reducts and a satisfaction equivalence. A family
of profiles with signature maps can use `ClassicInstitution` or its equivalent
room functor. Use `Inst.CoHom` for forward sentence translation with a backward
model reduct across institutions, and `Inst.Hom` for the reverse translation
direction on sentences relative to the signature functor. An exact fragment
can name the supported operations and observations in its signature and use
interpretations with explicit context as models. Fixed-sort equational profiles
can reuse `ManySorted` and give fallible operations an explicit result sort.
State satisfaction in both directions and prove identity and composition.
Use `Corridor.ModelExpansive` to obtain reflection of semantic consequence
when the reduct is surjective on objects.
If only a one-way guarantee holds, express it as a refinement or as a proved
bound on a defined observation. A scalar `Except` pipeline needs only the
conversion laws below.
[Institution API](../../../Silmaril/Logic/Institution/Defs.lean) · [Rooms and corridors](../../../Silmaril/Logic/Institution/Room.lean) · [Morphisms and comorphisms](../../../Silmaril/Logic/Institution/Morphism.lean) · [Fixed-sort equational logic](../../../Silmaril/Logic/Algebraic/ManySorted/Defs.lean)

`Numeric` and `Formats` lack a `Logic` dependency, and `Logic` lacks
dependencies on both datetime-owning regions. A consumer with all required
dependencies, such as `Languages` for a language-facing profile, can define
an instance there. Generic institution machinery can stay in `Logic` and be
parameterized over semantics. The `LogicGraph` view can register a shipped
institution or translation. Its entries are leaf records.
[Region dependencies](../../../regions.toml) · [Logic graph](../logic-graph.md)

### Datetime signature inclusions

[`Logic.Datetime`](../../../Silmaril/Logic/Datetime/Thms.lean) supplies a room and
a sentence-family room for each signature. A signature records a zone-query
capability and a set of installed keys. An inclusion preserves both enabled
queries and the literal spellings of installed keys. Zone references distinguish
built-in UTC, an explicit fixed offset and an installed key, even when their
readings agree. Alias traversal and versioned key lookup belong to the adapter.
An enabled query can still return no reading. The coordinate types and units
are fixed along every inclusion.

A bounded IANA/TZif adapter can use nominal `TimeZone.UnixTime`, `WallTime`,
and `Offset`. For a supplied `Rules`, assign `instantCovered := {i | rules.Supports i}`
and `localAt := rules.toLocal?`. Use `Rules.toLocal_isSome_iff` to justify the
coverage of successful reads and to prove totality on that support. Use
`Rules.mem_candidates_iff` to equate membership in the executable candidate
list with membership in the room's inverse fiber. For `NamedZone`, the
corresponding laws are `toLocal_isSome_iff` and `mem_resolveLocal_iff`. Pin the
release, decoded rules, admitted keys, half-open instant horizon and coordinate
convention. Populate `localComplete` only where there is evidence that the
supported fiber exhausts the chosen reference fiber. For a larger reference
horizon, this requires ruling out matching instants outside the supplied
interval, for example with a proved bound on candidate offsets.
[Zone laws](../../../Silmaril/Numeric/TimeZone/Thms.lean) · [Named-zone laws](../../../Silmaril/Numeric/TimeZone/Named/Thms.lean)

For a falsehoods bridge, express a complete gap by conjoining `.localComplete`
and `.candidatesEq … ∅`. An empty observed fiber with unknown completeness
only establishes no match within the supplied observations. A fold can refute
a uniqueness claim with two distinct candidates; `.mustResolve … {i}` is
equivalent to the observed fiber being the singleton `{i}` and requires an
actual candidate. `setInstitution` supports families of such claims on a
specified input domain. To transfer a claim between concrete profiles, prove
that the source interpretation is the target's reduct on the retained
observations and use `satisfaction` or `setSatisfaction`. Reflection of
consequence for a restricted class of models also requires admissible expansions.
[API definitions](../../../Silmaril/Logic/Datetime/Defs.lean) · [Checked fixtures](../../../Silmaril/Logic/Datetime/Tests.lean)

## Shared interoperability laws

1. **Identify the coordinate before comparing values.** Every boundary names
   the calendar or time scale, origin, unit, and observation it preserves.
   `CivilDate` is a day label. A local timestamp counts uniform days from local
   midnight on 1970-01-01. A `.utcInstant` tick count at these format boundaries
   is nominal Unix time with origin 1970-01-01 00:00:00 UTC. The physical
   coordinate in `UnixClock` is elapsed SI seconds from 1970-01-01 00:00:00 TAI.
   Use a selected clock convention to cross the physical/nominal boundary.
   Calendar epoch-day round trips require valid fields on the encoding side.
   [Gregorian inverses](../../../Silmaril/Numeric/Gregorian/Thms.lean) · [Clock coordinates](unix-clock.md#the-two-coordinates)
2. **Preserve semantic resolution until policy is supplied.** A full local
   reading is resolved against explicit rules. Its inverse is the entire
   supported candidate set, with membership equivalent to the forward
   relation. A bounded empty inverse means no match in the supplied support.
   It takes coverage evidence to diagnose a gap beyond that statement. Keep
   invalid fields, unavailable coverage, known gaps, and folds distinguishable
   where the adapter can establish them. Clock repeats and gaps form a second
   inverse relation. Compose by taking the union of every clock fiber over all
   matching zone candidates. Select candidates only at an explicitly named
   policy step, and state whether it orders nominal readings or physical
   instants. `ResolvePolicy` orders nominal readings. If a source supplies
   both an offset and a zone, state how mismatches are reported and which
   evidence the profile uses to filter candidates.
   [Zone candidate laws](../../../Silmaril/Numeric/TimeZone/Thms.lean) · [Physical candidate law](../../../Silmaril/Numeric/UnixInterop/Thms.lean)
3. **Keep source precision and offset evidence.** A reduced-precision month
   denotes its civil interval; using its first day as a representative takes
   an explicit choice. Distinguish absent offsets, a known numeric offset,
   an unknown local offset marker, and a zone annotation awaiting lookup.
   Under RFC 3339’s `-00:00` convention the UTC instant may be known while the
   local offset is unknown. The existing restricted parser rejects this
   spelling. A richer profile can preserve that evidence and state what its
   syntax actually determines. Carry unspecified fields until an explicit
   completion rule applies. An exact fractional value and the number of
   written digits are separate observations. Canonicalization or projection
   may drop spelling or annotations if the boundary states the loss.
   [Month intervals](iso8601-month.md) · [Current text profile](iso8601-calendar-profile.md) · [RFC 3339 §4.3](https://www.rfc-editor.org/rfc/rfc3339.html#section-4.3) · [RFC 9557 §2](https://www.rfc-editor.org/rfc/rfc9557.html#section-2)
4. **Characterize exact representation and supported inverses.** For a fixed
   kind, target unit and integer word type, an exact encoding returns a
   payload precisely when the source lies on the target grid and the quotient
   is in the inclusive destination range. Decoding the successful
   payload recovers the same denotation. Re-encoding a decoded admitted
   payload in the same descriptor recovers the count. A multi-leg exact route
   agrees with a direct route on their common successful domain. Each
   intermediate representation adds its own guard, so direct success alone
   gives no guarantee of success along that route. For Arrow ↔ Parquet,
   count and kind round-trip under the exact conversion laws. Preserve a
   discarded Arrow timezone annotation separately when the caller observes it.
   [Timestamp laws](../../../Silmaril/Numeric/Timestamp/Thms.lean) · [Columnar laws](../../../Silmaril/Formats/ColumnarTimestamp/Thms.lean) · [Date64 narrowing](../databases/arrow-date64-narrow.md)
5. **Compose checked stages in evaluation order.** On success, both stage
   contracts must hold for the same intermediate value. The first reached
   failure propagates with its cause intact and blocks later stages. Reuse
   `Except` and the stage errors, wrapping them with context where needed.
   In exact integer narrowing `precisionLoss` precedes `outOfRange`. Preserve
   nullable slot absence independently from a failing conversion. When a
   streaming API exposes a prefix, retain exactly the successful prefix and
   original row/group location prescribed by that API.
   [Conversion error laws](../../../Silmaril/Formats/ColumnarTimestamp/Thms.lean) · [Parquet timestamp events](../databases/parquet-timestamp-events.md)
6. **State a metric and domain for every approximation.** A rounding rule has
   an exact mathematical reference, a scale for the error, and a bound on
   its supported inputs. Report precision failure and overflow in checked
   exact paths. Floor, truncation, and nearest-even use their own signed or
   absolute residual bounds. When comparing encoded readings of the same
   physical instant, add clock and representation bounds expressed in the
   same units. In a general composition, if the first stage has error at most
   `e₁`, the second stage has pointwise error at most `e₂`, and its reference
   map is `L`-Lipschitz on both reached inputs, the triangle inequality gives
   `L * e₁ + e₂`. A zone boundary needs a separate offset-jump term or a
   proved same-segment restriction. State support, including whether it is
   empty, before drawing conclusions from a supremum.
   [Word and Binary64 contracts](unix-representation.md) · [Composed clock bounds](unix-interop.md#encoded-clock-comparisons)
7. **Distinguish duration operations by their action.** Elapsed SI duration
   acts by translation on a physical instant axis. A nominal tick difference
   acts on its chosen count coordinate. Civil day and month periods act on
   civil values under calendar and month-end policy. A calendar period needs
   an anchor and, when projected to physical time, zone and clock context.
   For a civil-then-elapsed operation specify the order, start/end rules and
   any local resolution needed between the steps. Check identity and
   composition only under the operation's actual laws and validity domain.
   Across a leap or offset change the corresponding elapsed lengths can
   differ. [Leap day lengths](unix-clock.md#signed-leap-schedule-and-published-support) · [Civil month intervals](iso8601-month.md)
8. **Make context part of the contract.** Pin the interpretation profile or
   standards edition and pass the dataset, release or revision, provenance
   (including artifact hash where applicable), support interval, and policy
   needed by the operation. An adapter that uses multiple contexts must check
   the source domain and each reached intermediate domain. A tzdb name or a
   nominal epoch alone supplies no evidence that two versions agree. To reuse
   an exact result under new context, prove agreement over the relevant
   inputs and, for inverse observations, over their candidate sets. Carry
   unsupported horizons, disagreement and extrapolation policy explicitly.
   [Pinned IERS support](unix-clock.md#signed-leap-schedule-and-published-support) · [Bounded TZif profile](tzif.md#supported-intervals) · [Format edition pins](../databases/arrow-parquet-coverage.md#pinned-specifications)

## Checked composition

The example parses known-offset text, normalizes the reading to nominal Unix
nanoseconds and passes it to the existing UTC-adjusted Parquet encoder. It
uses the same `Metadata` type as `Parquet.Timestamp.Descriptor`. The Lean
example proves that, given successful text parsing, encoding succeeds with
the given signed payload exactly when the two nominal nanosecond coordinates
agree. The checks exercise offset normalization across the epoch, precision
loss for a coarser unit, one-nanosecond Int64 overflow, and an unresolved
offset rejected by the parser before the precision check. This is a scalar
boundary with a caller-supplied descriptor. Footer and page admission,
leap-aware UTC and zone resolution are separate stages.
[Lean example](../../../Silmaril/Formats/Parquet/Timestamp/Examples.lean) · [Parquet descriptor and annotation admission](../../../Silmaril/Formats/Parquet/Timestamp/Defs.lean)

```sh
lake build --wfail +Silmaril.Formats.Parquet.Timestamp.Examples
```

The datetime profile bridge extends this scalar composition to RFC 3339,
CBOR tags 0 and 1, MessagePack, and ordinary-second HTTP and mail values.
Its ISO week and ordinal adapters encode Parquet DATE epoch days.
[Datetime and Parquet bridge](../databases/datetime-parquet-interop.md)

## Bridges after the profile tracks land

| Track | First integration to review |
| --- | --- |
| Text and wire profiles | Project richer text semantics to the existing exact ticks or Gregorian dates when the profile supplies sufficient fields and offset evidence. Keep incomplete values in the text profile. Validate that the exact projection agrees with the existing restricted parser on the common language. Connect to `ColumnarTimestamp` only once kind and unit are determined. |
| Zone and leap datasets | Connect checked zone data to `TimeZone.Schedule`/`NamedZone` with coverage and release evidence, and checked leap data to `UnixClock.Schedule`/`Convention` with explicit clock origin and support. Reuse `UnixInterop` to prove the final candidate relation. Document how TZif footer expansion, unspecified segments and offset validation affect supported lookups. |
| Platform and calendar APIs | Relate documented platform epochs, fields, week/month operations, range, rounding and disambiguation to `Gregorian`, `UnixRepresentation` and `UnixProfiles.Integration`. Prove agreement with the supported exact projections and characterize compatibility quirks by explicit profile. Attach legacy Parquet DATE/INT96 rebasing to a known writer/data profile and check its applicability before the existing payload projection. |
| Astronomy and additional time scales | Specify each scale, epoch, physical unit, supplied observations and interpolation or extrapolation domain in the owning scientific model. Bridge through a stated scale/epoch map to the physical clock model, exposing a proved error budget for approximate transformations. |

Promote a shared definition when distinct landed clients need the same
observation and agree on its domain and laws. For the current handoff, use
the existing projections for `TimeZone.CivilReading`,
`UnixRepresentation.CivilTime`, and `ColumnarTimestamp.LocalDateTime`. A first
cross-profile bridge can prove equality on their common valid wall-tick
domain without requiring a replacement civil carrier. Leave versioned
datasets, wire codecs, platform/calendar implementations, and scientific
models with their respective tracks.

## Survey baseline

The module inventory uses main at `a1dd090f4eb41c3075d4f14ee77f59ef79445f1e`.
An open-PR title/branch scan and merge-base file diffs on 2026-11-30 found no
open datetime implementation PR touching the surveyed modules. The adjacent
Parquet bridge #5520 merged during the survey. It covers opaque Binary and
other admitted physical leaves, with schema and event laws for preserving
layout and late errors. The open ONNX profile institution #5503 illustrates
a profile map in `Languages` with a model reduct and satisfaction laws.
Neither change overlaps this contract's files.
[Main baseline](https://github.com/hiloopai/silmaril-lean/tree/a1dd090f4eb41c3075d4f14ee77f59ef79445f1e) · [Parquet-to-IPC #5520](https://github.com/hiloopai/silmaril-lean/pull/5520) · [ONNX profile institution #5503](https://github.com/hiloopai/silmaril-lean/pull/5503)
