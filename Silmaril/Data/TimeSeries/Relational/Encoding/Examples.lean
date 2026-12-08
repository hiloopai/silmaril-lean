module

import Silmaril.Data.TimeSeries.Relational.Encoding.Thms

/-!
# Worked examples for relational time-series table encodings

Demonstrates all four encoding schemes, explicit failure/duplicate/order policies,
pluggable scalar timestamp decoders (as supplied by Parquet, Feather, and SQLite
profiles), schema `ColumnMap` pullback, `AlignedColumns` equivalence, row reindexing
and `orderRows`, `Silmaril.Godel.Codec` roundtrips, `FormatRelation` lifting, and
`Database.Packed` decoding.
-/

namespace Silmaril.Data.TimeSeries.Relational.Encoding.Examples

open Silmaril.Data.TimeSeries
open Silmaril.Relational

/-! ## 1. Explicit timestamp & value columns with nullable cells and extra metadata

Models a three-column Parquet/Feather-style table (`ts : Option Int`, `val : Option Int`,
`sensor : String`) with a pluggable scalar timestamp decoder `Option Int → Option Timestamp`
that rejects nulls and negative ticks. -/

private structure EpochMillis where
  millis : Nat
  deriving DecidableEq, Repr

private def decodeEpochMillis : Option Int → Option EpochMillis
  | some n => if 0 ≤ n then some ⟨n.toNat⟩ else none
  | none => none

private def encodeEpochMillis (t : EpochMillis) : Option Int :=
  some (t.millis : Int)

private theorem decode_encodeEpochMillis (t : EpochMillis) :
    decodeEpochMillis (encodeEpochMillis t) = some t := by
  simp [decodeEpochMillis, encodeEpochMillis]

private inductive SensorCol
  | ts
  | reading
  | sensor
  deriving DecidableEq

private def sensorCell : SensorCol → Type
  | .ts => Option Int
  | .reading => Option Int
  | .sensor => String

private def mkSensorRow (tag : String) (t : Option Int) (v : Option Int) :
    Row (id : SensorCol → SensorCol) sensorCell
  | .ts => t
  | .reading => v
  | .sensor => tag

private def explicitSpec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) sensorCell EpochMillis Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := decodeEpochMillis
  decodeValue := id

private def explicitCodec : TableCodec (Table (id : SensorCol → SensorCol) sensorCell) EpochMillis Int :=
  explicitSpec.toCodec encodeEpochMillis some (mkSensorRow "s0")
    (fun _ _ => rfl) (fun _ _ => rfl) decode_encodeEpochMillis (fun _ => rfl)

private def sampleSeries : PackedSeries EpochMillis Int :=
  PackedSeries.ofList [⟨⟨1000⟩, 42⟩, ⟨⟨2000⟩, 45⟩, ⟨⟨2000⟩, 47⟩]

-- Lossless encode/decode roundtrip (preserves repeated timestamp 2000 and row order).
example : explicitCodec.decode? (explicitCodec.encode sampleSeries) = some sampleSeries :=
  explicitCodec.decode_encode sampleSeries

-- Same roundtrip over `AlignedColumns` via `TableCodec.equivTable AlignedColumns.rowsEquiv`.
private def explicitAlignedCodec :
    TableCodec (AlignedColumns (id : SensorCol → SensorCol) sensorCell) EpochMillis Int :=
  explicitSpec.alignedCodec encodeEpochMillis some (mkSensorRow "s0")
    (fun _ _ => rfl) (fun _ _ => rfl) decode_encodeEpochMillis (fun _ => rfl)

example : explicitAlignedCodec.decode? (explicitAlignedCodec.encode sampleSeries) = some sampleSeries :=
  explicitAlignedCodec.decode_encode sampleSeries

-- Pluggable timestamp post-decoding via `bindTime` equals composing inside `ExplicitColumnSpec`.
private def rawExplicitSpec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) sensorCell (Option Int) Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := some
  decodeValue := id

example :
    (rawExplicitSpec.decoder .rejectInvalid).bindTime decodeEpochMillis =
      explicitSpec.decoder .rejectInvalid :=
  ExplicitColumnSpec.bindTime_decoder rawExplicitSpec decodeEpochMillis

/-! ## 2. Failure/null semantics, duplicate handling, and timestamp ordering -/

private def dirtyTable : Table (id : SensorCol → SensorCol) sensorCell :=
  [ mkSensorRow "s0" (some 100) (some 10),
    mkSensorRow "s0" none (some 20),       -- null timestamp
    mkSensorRow "s0" (some (-5)) (some 30), -- negative timestamp rejected by scalar decoder
    mkSensorRow "s0" (some 100) (some 11),  -- duplicate timestamp 100
    mkSensorRow "s0" (some 200) none,       -- null reading
    mkSensorRow "s0" (some 200) (some 25) ]

-- Strict mode rejects any null or invalid cell.
example : (explicitSpec.decoder .rejectInvalid).decode? dirtyTable = none := rfl

-- Drop-invalid mode keeps the 3 valid rows in their original relative order.
example :
    ((explicitSpec.decoder .dropInvalid).decode? dirtyTable).map PackedSeries.toList =
      some [⟨⟨100⟩, 10⟩, ⟨⟨100⟩, 11⟩, ⟨⟨200⟩, 25⟩] := rfl

-- Duplicate policies over the valid observations `[100↦10, 100↦11, 200↦25]`:
private abbrev msLe (a b : EpochMillis) : Prop := a.millis ≤ b.millis
private abbrev msLt (a b : EpochMillis) : Prop := a.millis < b.millis

example :
    ((explicitSpec.decoder .dropInvalid).withDuplicates .reject).decode? dirtyTable = none := rfl

example :
    (((explicitSpec.decoder .dropInvalid).withDuplicates .keepFirst).decode? dirtyTable).map
      PackedSeries.toList = some [⟨⟨100⟩, 10⟩, ⟨⟨200⟩, 25⟩] := rfl

example :
    (((explicitSpec.decoder .dropInvalid).withDuplicates .keepLast).decode? dirtyTable).map
      PackedSeries.toList = some [⟨⟨100⟩, 11⟩, ⟨⟨200⟩, 25⟩] := rfl

-- Order policies: non-decreasing accepts `[100, 100, 200]`; strictly increasing rejects it,
-- but accepts after `keepLast` deduplication.
example :
    (((explicitSpec.decoder .dropInvalid).withOrderBy msLe msLt .requireNonDecreasing).decode?
      dirtyTable).isSome = true := rfl

example :
    ((explicitSpec.decoder .dropInvalid).withOrderBy msLe msLt .requireStrictlyIncreasing).decode?
      dirtyTable = none := rfl

example :
    (((explicitSpec.decoder .dropInvalid).withSeriesPolicyBy msLe msLt .keepLast
      .requireStrictlyIncreasing).decode? dirtyTable).map PackedSeries.toList =
      some [⟨⟨100⟩, 11⟩, ⟨⟨200⟩, 25⟩] := rfl

/-! ## 3. SQLite-style dynamic tagged cells & schema `ColumnMap` pullback -/

private inductive SqlCell
  | null
  | int (n : Int)
  | text (s : String)
  deriving DecidableEq

private def decodeSqlTime : SqlCell → Option Int
  | .int n => some n
  | _ => none

private def decodeSqlVal : SqlCell → Option Int
  | .int n => some n
  | _ => none

private def sqlNarrowSpec :
    ExplicitColumnSpec (fun _ : TwoCol => ()) (fun _ : Unit => SqlCell) Int Int where
  timeCol := .first
  valueCol := .second
  decodeTime := decodeSqlTime
  decodeValue := decodeSqlVal

private def wideColMap : ColumnMap (fun _ : TwoCol => ()) (fun _ : Fin 3 => ()) where
  index
    | .first => ⟨1, by decide⟩
    | .second => ⟨2, by decide⟩
  label_eq
    | .first => rfl
    | .second => rfl

-- Pulling a 3-column table back to 2 columns agrees with pushing the spec to the 3-column schema.
example :
    (sqlNarrowSpec.decoder .rejectInvalid).contramap (pullTable wideColMap id) =
      (sqlNarrowSpec.pushAlongColumnMap wideColMap id).decoder .rejectInvalid :=
  ExplicitColumnSpec.decoder_pullTable wideColMap id sqlNarrowSpec .rejectInvalid

/-! ## 4. Implicit uniform grid timestamps (`ImplicitTimeSpec.uniform`) -/

private def uniformSpec :
    ImplicitTimeSpec (id : Unit → Unit) (oneColCell (Option Int)) Nat Int :=
  ImplicitTimeSpec.uniform () id 1000 100

private def uniformTable : Table (id : Unit → Unit) (oneColCell (Option Int)) :=
  [mkOneColRow (some 7), mkOneColRow none, mkOneColRow (some 9)]

-- Strict mode rejects the null sample at index 1; dropInvalid preserves original slot times 1000 and 1200.
example : (uniformSpec.decoder .rejectInvalid).decode? uniformTable = none := rfl

example :
    ((uniformSpec.decoder .dropInvalid).decode? uniformTable).map PackedSeries.toList =
      some [⟨1000, 7⟩, ⟨1200, 9⟩] := rfl

private def uniformCodec :
    Silmaril.Godel.Codec
      {ps : PackedSeries Nat Int // MatchesSchedule uniformSpec.timeAt ps}
      (Table (id : Unit → Unit) (oneColCell (Option Int))) :=
  uniformSpec.scheduledCodec some mkOneColRow (fun _ => rfl) (fun _ => rfl)

private def scheduledSample :
    {ps : PackedSeries Nat Int // MatchesSchedule uniformSpec.timeAt ps} :=
  ⟨PackedSeries.ofList [⟨1000, 7⟩, ⟨1100, 8⟩, ⟨1200, 9⟩], fun ⟨k, hk⟩ => by
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl⟩

example : uniformCodec.decode? (uniformCodec.encode scheduledSample) = some scheduledSample :=
  uniformCodec.decode_encode scheduledSample

/-! ## 5. Explicit tick-index column (`TickIndexSpec`) -/

private def tickSpec :
    TickIndexSpec (id : TwoCol → TwoCol) (twoColCell (Option Nat) (Option Int)) Nat Nat Int :=
  TickIndexSpec.uniformNat .first .second id id 1000 50

private def tickTable : Table (id : TwoCol → TwoCol) (twoColCell (Option Nat) (Option Int)) :=
  [mkTwoColRow (some 0) (some 10), mkTwoColRow (some 3) (some 20), mkTwoColRow (some 10) (some 30)]

example :
    ((tickSpec.decoder .rejectInvalid).decode? tickTable).map PackedSeries.toList =
      some [⟨1000, 10⟩, ⟨1150, 20⟩, ⟨1500, 30⟩] := rfl

-- Fallible roundtrip via partial inverse `t ↦ if t ≥ 1000 ∧ (t - 1000) % 50 = 0 then ...`.
private def timeToTick? (t : Nat) : Option Nat :=
  if 1000 ≤ t ∧ (t - 1000) % 50 = 0 then some ((t - 1000) / 50) else none

private theorem tickToTime_of_timeToTick? (t k : Nat) (h : timeToTick? t = some k) :
    tickSpec.tickToTime k = t := by
  unfold timeToTick? at h
  by_cases hc : 1000 ≤ t ∧ (t - 1000) % 50 = 0
  · simp [hc] at h
    subst h
    change 1000 + (t - 1000) / 50 * 50 = t
    omega
  · simp [hc] at h

example (ps : PackedSeries Nat Int)
    (table : Table (id : TwoCol → TwoCol) (twoColCell (Option Nat) (Option Int)))
    (henc : tickSpec.encodeWith? timeToTick? (fun k => some (some k)) (fun v => some (some v))
      mkTwoColRow ps = some table) :
    (tickSpec.decoder .rejectInvalid).decode? table = some ps :=
  tickSpec.decode_encodeWith? timeToTick? (fun k => some (some k)) (fun v => some (some v))
    mkTwoColRow (fun _ _ => rfl) (fun _ _ => rfl) tickToTime_of_timeToTick?
    (fun _ _ h => Option.some.inj h ▸ rfl) (fun _ _ h => Option.some.inj h ▸ rfl) ps table henc

/-! ## 6. Irregular delta-encoded timestamps (`DeltaSpec`) -/

private def signedDeltaSpec :
    DeltaSpec (id : TwoCol → TwoCol) (twoColCell (Option Int) (Option Int)) Int Int Int :=
  DeltaSpec.canonical id id 1000 (· + ·)

private def signedDeltaCodec :
    TableCodec (Table (id : TwoCol → TwoCol) (twoColCell (Option Int) (Option Int))) Int Int :=
  signedDeltaSpec.toCodec (fun curr prev => curr - prev) some some mkTwoColRow
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun prev curr => by change prev + (curr - prev) = curr; omega)

private def irregularSeries : PackedSeries Int Int :=
  PackedSeries.ofList [⟨1000, 1⟩, ⟨1015, 2⟩, ⟨1015, 3⟩, ⟨1005, 4⟩]

example : signedDeltaCodec.decode? (signedDeltaCodec.encode irregularSeries) = some irregularSeries :=
  signedDeltaCodec.decode_encode irregularSeries

-- Fallible nonnegative `Nat` delta encoding: succeeds iff timestamps are non-decreasing from origin.
private def natDeltaSpec :
    DeltaSpec (id : TwoCol → TwoCol) (twoColCell Nat Int) Nat Nat Int :=
  DeltaSpec.canonical some some 100 (· + ·)

private def natSub? (curr prev : Nat) : Option Nat :=
  if prev ≤ curr then some (curr - prev) else none

example (ps : PackedSeries Nat Int)
    (table : Table (id : TwoCol → TwoCol) (twoColCell Nat Int))
    (henc : natDeltaSpec.encodeWith? natSub? some some mkTwoColRow ps = some table) :
    (natDeltaSpec.decoder .rejectInvalid).decode? table = some ps :=
  natDeltaSpec.decode_encodeWith? natSub? some some mkTwoColRow
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => Option.some.inj h ▸ rfl)
    (fun _ _ h => Option.some.inj h ▸ rfl)
    (fun prev curr d h => by
      unfold natSub? at h
      by_cases hc : prev ≤ curr
      · simp [hc] at h; subst h; change prev + (curr - prev) = curr; omega
      · simp [hc] at h)
    ps table henc

-- Under `dropInvalid`, a null value still advances the cumulative timestamp clock,
-- while a null delta fails the whole table.
private def deltaTableWithNullVal :
    Table (id : TwoCol → TwoCol) (twoColCell (Option Int) (Option Int)) :=
  [mkTwoColRow (some 10) (some 1), mkTwoColRow (some 25) none, mkTwoColRow (some 5) (some 3)]

example :
    ((signedDeltaSpec.decoder .dropInvalid).decode? deltaTableWithNullVal).map PackedSeries.toList =
      some [⟨1010, 1⟩, ⟨1040, 3⟩] := rfl

private def deltaTableWithNullDelta :
    Table (id : TwoCol → TwoCol) (twoColCell (Option Int) (Option Int)) :=
  [mkTwoColRow (some 10) (some 1), mkTwoColRow none (some 2)]

example : (signedDeltaSpec.decoder .dropInvalid).decode? deltaTableWithNullDelta = none := rfl

/-! ## 7. Row reindexing, `FormatRelation` lifting, and `Database.Packed` lookup -/

private def rev2 : Fin 2 ≃ Fin 2 where
  toFun i := i.rev
  invFun i := i.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private def twoRowTable : Table (id : SensorCol → SensorCol) sensorCell :=
  [mkSensorRow "s0" (some 10) (some 1), mkSensorRow "s0" (some 20) (some 2)]

example :
    ((explicitSpec.decoder .rejectInvalid).decode? (reindexTable twoRowTable rev2)).map
      PackedSeries.toList = some [⟨⟨20⟩, 2⟩, ⟨⟨10⟩, 1⟩] := rfl

-- Lifting a version-lattice join `r₁ ⊔ r₂` preserves the join structure.
example (r₁ r₂ : FormatRelation (Table (id : SensorCol → SensorCol) sensorCell)) :
    (explicitSpec.decoder .rejectInvalid).formatRelation (r₁ ⊔ r₂) =
      (explicitSpec.decoder .rejectInvalid).formatRelation r₁ ⊔
        (explicitSpec.decoder .rejectInvalid).formatRelation r₂ :=
  TableDecoder.formatRelation_sup (explicitSpec.decoder .rejectInvalid) r₁ r₂

-- Decoding a named table out of `Database.Packed`.
private abbrev SensorTables : Unit → Type :=
  fun _ => Table (id : SensorCol → SensorCol) sensorCell

private def sampleDB : Database.Packed String SensorTables
  | "readings" => some ⟨(), twoRowTable⟩
  | _ => none

example :
    (decodePackedDatabase sampleDB (fun _ => explicitSpec.decoder .rejectInvalid) "readings").map
      PackedSeries.toList = some [⟨⟨10⟩, 1⟩, ⟨⟨20⟩, 2⟩] := rfl

example :
    decodePackedDatabase sampleDB (fun _ => explicitSpec.decoder .rejectInvalid) "missing" = none := rfl

end Silmaril.Data.TimeSeries.Relational.Encoding.Examples
