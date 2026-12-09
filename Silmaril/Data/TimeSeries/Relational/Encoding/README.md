# Relational Table Encodings for Typed Time Series

This directory connects `Silmaril.Data.TimeSeries.Series` to Silmaril's generic
relational table models (`Silmaril.Relational.Table`, `AlignedColumns`, `Rows`,
`ColumnMap`, `FormatRelation`, and `Database`) and codec abstraction
(`Silmaril.Godel.Codec`).

## Modules

| Module | Role |
| --- | --- |
| `Silmaril.Data.TimeSeries.Relational.Encoding.Defs` | `PackedSeries`, reindexing, explicit policies, `TableDecoder`, `TableCodec`, `FormatRelation` / `Database` bridges, and the four encoding schemes |
| `Silmaril.Data.TimeSeries.Relational.Encoding.Thms` | Public laws for policies, transport, reindexing, `ColumnMap` pullback, `FormatRelation` lifting, and roundtrips/codecs for all four schemes |
| `Silmaril.Data.TimeSeries.Relational.Encoding.Examples` | Executable, kernel-checked examples across all schemes, policies, and bridges |
| `Silmaril.Proofs.Data.TimeSeries.Relational.Encoding.Laws` | Non-trivial proofs supporting `Thms.lean` (internal to `Data.TimeSeries`) |

## Representation Model and Explicit Semantics

A table carrier `Carrier` represents a length-indexed time series
`PackedSeries Time Value := Σ n : Nat, Series n Time Value` via a partial decoder:

```lean
structure TableDecoder (Carrier Time Value : Type*) where
  decode? : Carrier → Option (PackedSeries Time Value)

def TableDecoder.Represents (dec : TableDecoder Carrier Time Value)
    (table : Carrier) (series : PackedSeries Time Value) : Prop :=
  dec.decode? table = some series
```

Three orthogonal semantic choices are explicit and composable:

| Axis | Type | Options & Semantics |
| --- | --- | --- |
| **Cell / row failure** | `FailurePolicy` | `rejectInvalid` (default: any `none` cell fails the whole table; preserves exact length `table.length`, agreeing with `decodeListExact`) vs. `dropInvalid` (omits failed rows in relative order; `n ≤ table.length`). |
| **Duplicate timestamps** | `DuplicatePolicy` | `allow` (keep all in table order), `reject` (fail if any timestamp repeats), `keepFirst`, `keepLast`. Every non-`allow` policy guarantees `Nodup` timestamps. |
| **Timestamp order** | `OrderPolicy` | `preserveRowOrder` (table row index order is observation order), `requireNonDecreasing` (consecutive chain under `le`), `requireStrictlyIncreasing` (consecutive chain under `lt`; implies `Nodup` for `IsStrictOrder`). |

When policies are composed via `withSeriesPolicyBy`, stages run in order:
1. cell failure handling, 2. duplicate handling, 3. timestamp order validation.

## Encoding Schemes

1. **`ExplicitColumnSpec`** — Explicit timestamp and value columns in any typed
   schema (extra metadata columns allowed), parameterized by fallible decoders
   `decodeTime : Cell (kind timeCol) → Option Time` and
   `decodeValue : Cell (kind valueCol) → Option Value`.
   - Agrees with `Series.ofTable` when decoders are total (`decodeExact_total`).
   - Commutes with bijective row reindexing (`decodeListExact_reindexTable_equiv`),
     keyed `Relational.orderRows` (`decodeOrderedRows_comp`), and schema
     `ColumnMap` pullback (`decoder_pullTable`).
   - Provides total (`encodeWith`, `toCodec`, `canonicalCodec`, `alignedCodec`)
     and fallible (`encodeWith?`, `decode_encodeWith?`) roundtrips.
2. **`ImplicitTimeSpec`** — Value-only column plus an index-to-time schedule
   `timeAt : Nat → Time` (with `ImplicitTimeSpec.uniform` for `origin + i • step`
   in any `AddMonoid`).
   - Under `dropInvalid`, surviving rows keep the timestamp `timeAt i` of their
     original table position `i` (`dropInvalid_mem`).
   - Lossless roundtrip (`decode_encodeWith_of_matchesSchedule`) and
     `Silmaril.Godel.Codec` (`scheduledCodec`) on `{ps // MatchesSchedule timeAt ps}`.
3. **`TickIndexSpec`** — Explicit tick-index and value columns mapped through
   `tickToTime : Tick → Time` (with `uniformNat` / `uniformInt` constructors).
   - Factors as explicit tick decoding followed by `TableDecoder.mapTime`
     (`decoder_eq_explicit_mapTime`).
   - Fallible roundtrip via partial inverse `timeToTick?` (`decode_encodeWith?`).
4. **`DeltaSpec`** — Cumulative timestamp deltas from `origin` via
   `addDelta : Time → Delta → Time` plus a value column.
   - Missing delta always rejects the table (cumulative clock is lost); under
     `dropInvalid`, a missing value advances the running clock and drops the
     observation.
   - Unconditional roundtrip (`decode_encodeWith`, `toCodec`, `alignedCodec`) for
     total `subTime` (e.g. signed deltas) and fallible roundtrip
     (`decode_encodeWith?`) for constrained deltas (e.g. `Nat` or bounded `Int64`).

## Integration Guide for Storage-Format Profiles (Parquet, Feather, SQLite)

No format-specific profiles are hardcoded here. To plug a format profile into
this layer:

1. **Scalar timestamp / value decoding**: Supply `decodeTime : TimeCell → Option Timestamp`
   and `decodeValue : ValueCell → Option Measurement` directly to
   `ExplicitColumnSpec` (or decode raw scalar cells first and compose via
   `TableDecoder.bindTime` / `bindAxes`; `ExplicitColumnSpec.bindTime_decoder`
   proves the two are identical).
2. **Table carrier adaptation**: Transport from a format-specific carrier (e.g.,
   Feather `V2.FlatTable`, Parquet `FlatScan.Batch`, or SQLite rows) via
   `TableDecoder.contramap` (total) or `TableDecoder.contramapOption` (fallible
   schema/type check), or use `toAlignedColumns` / `alignedDecoder` for
   `AlignedColumns`.
3. **Byte-level format relations**: Lift any `Relational.FormatRelation Table`
   to `Relational.FormatRelation (PackedSeries Time Value)` via
   `TableDecoder.formatRelation`. Lifting is monotone (`formatRelation_mono`),
   respects `FormatObject.Hom` (`formatRelation_hom`), and commutes with lattice
   joins (`formatRelation_sup`, `formatRelation_iSup`).
4. **Databases**: Decode named tables from `Database.Packed` or
   `Database.Dependent` via `decodePackedDatabase` / `decodeDependentDatabase`.
