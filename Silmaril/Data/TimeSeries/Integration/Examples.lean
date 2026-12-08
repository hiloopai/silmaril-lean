module

import Silmaril.Data.TimeSeries
import Silmaril.Formats.TimeSeriesTimestamp.Thms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal
import all Init.Data.Nat.ToString
meta import Silmaril.Formats.TimeSeriesTimestamp.Defs

/-!
# End-to-end integration examples for time series, relational encodings, grids, datetime, and formats

Exercises the full stack together:
1. Typed `Silmaril.Relational.Table` and `AlignedColumns` schemas composing existing logical
   format cell decoders from `Silmaril.Formats.TimeSeriesTimestamp` (Parquet, Arrow / Feather V2,
   Feather V1, and explicitly ordered SQLite Unix-seconds and ISO 8601 UTF-8 text queries) with
   `Relational.Encoding.ExplicitColumnSpec` to recover the exact same `PackedSeries Instant Int`.
2. Meaningful rejections: null cells (strict vs drop-invalid), wall-clock / unzoned columns,
   unordered SQLite `ResultRows.bag` / `ResultRows.relation`, and SQLite non-affinity.
3. Representation comparison across `ExplicitColumnSpec`, `ImplicitTimeSpec.uniform`,
   `TickIndexSpec.uniformNat`, and `DeltaSpec` on dense vs sparse schedules, using the
   `Relational.Encoding.Grid` agreement laws and `Datetime.TickSchedule`'s `Grid` delegation.
4. Missing tick (sparse on-grid, exact discretization) vs irregular off-grid timestamps
   (lossy floor discretization, same-bin collision with no coalescing, and `candidates`
   error-budget admission via `Datetime.TickSchedule.discretize_mem_candidates`).
-/

namespace Silmaril.Data.TimeSeries.Integration.Examples

open scoped NNReal
open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Grid
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Data.TimeSeries.Relational.Encoding
open Silmaril.Formats.TimeSeriesTimestamp
open Silmaril.Numeric.Timestamp (Ticks)
open Silmaril.Relational
open Silmaril.SQLite.Relational (SqlValue Text)

/-! ## 1. Shared sparse datetime series across Parquet, Arrow / Feather V2, Feather V1, and SQLite -/

/-- Uniform 10-second UTC schedule anchored at `2023-11-14T22:13:20Z` (`1700000000` Unix seconds). -/
private def tenSecSchedule : TickSchedule .utcInstant .second :=
  ⟨⟨1700000000⟩, 10, by decide⟩

/-- Sparse natural ticks `[0, 1, 3]` (omitting tick `2`). -/
private def sparseTicks : Fin 3 → Nat := ![0, 1, 3]

private theorem sparseTicks_strictMono : StrictMono sparseTicks := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> decide

private def sparseValues : Fin 3 → Int := ![10, 20, 40]

/-- Sparse on-grid series in second ticks (`1700000000s`, `1700000010s`, `1700000030s`). -/
private def sparseSecSeries : Series 3 (Ticks .utcInstant .second) Int :=
  tenSecSchedule.ofSparseSchedule (fun i => (sparseTicks i : Int)) sparseValues

/-- Same sparse series normalized to canonical nominal Unix nanoseconds (`Instant`). -/
private def targetSparseSeries : Series 3 Instant Int :=
  toNanoseconds sparseSecSeries

private def targetSparsePacked : PackedSeries Instant Int :=
  PackedSeries.ofSeries targetSparseSeries

/-- Shared 3-column relational schema carrying timestamp, nullable reading, and sensor tag. -/
private inductive SensorCol
  | ts
  | reading
  | sensor
  deriving DecidableEq

private def sensorCell (TimeCell : Type) : SensorCol → Type
  | .ts => TimeCell
  | .reading => Option Int
  | .sensor => String

private def mkSensorRow {TimeCell : Type} (tag : String) (t : TimeCell) (v : Option Int) :
    Relational.Row (id : SensorCol → SensorCol) (sensorCell TimeCell)
  | .ts => t
  | .reading => v
  | .sensor => tag

/-- 1a. Parquet `TIMESTAMP(MILLIS, isAdjustedToUTC = true)` typed relational table. -/
private def parquetSpec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) (sensorCell (Option Int64)) Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := Parquet.decodeCell? (Parquet.utc .millis)
  decodeValue := id

private def parquetTable : Table (id : SensorCol → SensorCol) (sensorCell (Option Int64)) :=
  [ mkSensorRow "s0" (some 1700000000000) (some 10),
    mkSensorRow "s0" (some 1700000010000) (some 20),
    mkSensorRow "s0" (some 1700000030000) (some 40) ]

/-- 1b. Arrow / Feather V2 `Timestamp(Microsecond, tz = "Europe/Paris")` typed relational table. -/
private def arrowSpec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) (sensorCell (Option Int64)) Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := Arrow.decodeCell? .anyNonEmpty (Arrow.zoned .microsecond "Europe/Paris")
  decodeValue := id

private def arrowTable : Table (id : SensorCol → SensorCol) (sensorCell (Option Int64)) :=
  [ mkSensorRow "s0" (some 1700000000000000) (some 10),
    mkSensorRow "s0" (some 1700000010000000) (some 20),
    mkSensorRow "s0" (some 1700000030000000) (some 40) ]

/-- 1c. Feather V1 `TimestampMetadata(unit = 0 [SECOND], timezone = "UTC")` typed relational table. -/
private def featherV1Spec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) (sensorCell (Option FeatherV1.Scalar))
      Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := FeatherV1.decodeCell? .utcOnly (.timestamp 0 "UTC")
  decodeValue := id

private def featherV1Table :
    Table (id : SensorCol → SensorCol) (sensorCell (Option FeatherV1.Scalar)) :=
  [ mkSensorRow "s0" (some (.int64 1700000000)) (some 10),
    mkSensorRow "s0" (some (.int64 1700000010)) (some 20),
    mkSensorRow "s0" (some (.int64 1700000030)) (some 40) ]

/-- 1d. SQLite explicitly tagged `INTEGER` Unix seconds over `ResultRows` gated by
`Sqlite.requireOrdered?` via `TableDecoder.contramapOption`. -/
private def sqliteCellInt : SqlValue → Option Int
  | .integer n => some n.toInt
  | _ => none

private inductive SqlSensorCol
  | ts
  | reading
  | sensor
  deriving DecidableEq

private def sqlSensorCell : SqlSensorCol → Type
  | .ts => SqlValue
  | .reading => SqlValue
  | .sensor => String

private def mkSqlRow (tag : String) (t v : SqlValue) :
    Relational.Row (id : SqlSensorCol → SqlSensorCol) sqlSensorCell
  | .ts => t
  | .reading => v
  | .sensor => tag

private def sqliteUnixSpec :
    ExplicitColumnSpec (id : SqlSensorCol → SqlSensorCol) sqlSensorCell Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := Sqlite.decodeCell? .unixSecondsInt64
  decodeValue := sqliteCellInt

private def sqliteUnixOrderedDecoder :
    TableDecoder (ResultRows (Relational.Row (id : SqlSensorCol → SqlSensorCol) sqlSensorCell))
      Instant Int :=
  (sqliteUnixSpec.decoder .rejectInvalid).contramapOption Sqlite.requireOrdered?

private def sqliteUnixRows :
    ResultRows (Relational.Row (id : SqlSensorCol → SqlSensorCol) sqlSensorCell) :=
  .ordered
    [ mkSqlRow "s0" (.integer 1700000000) (.integer 10),
      mkSqlRow "s0" (.integer 1700000010) (.integer 20),
      mkSqlRow "s0" (.integer 1700000030) (.integer 40) ]

/-- 1e. SQLite explicitly tagged UTF-8 `ISO8601` text with mixed UTC and fixed offsets
(`Z`, `+01:00`, `-05:00`) denoting the exact same instants. -/
private def sqliteIsoSpec :
    ExplicitColumnSpec (id : SqlSensorCol → SqlSensorCol) sqlSensorCell Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := Sqlite.decodeCell? (.iso8601Utf8Text .second)
  decodeValue := sqliteCellInt

private def sqliteIsoOrderedDecoder :
    TableDecoder (ResultRows (Relational.Row (id : SqlSensorCol → SqlSensorCol) sqlSensorCell))
      Instant Int :=
  (sqliteIsoSpec.decoder .rejectInvalid).contramapOption Sqlite.requireOrdered?

private def sqliteIsoRows :
    ResultRows (Relational.Row (id : SqlSensorCol → SqlSensorCol) sqlSensorCell) :=
  .ordered
    [ mkSqlRow "s0" (.text (Text.utf8 "2023-11-14T22:13:20Z")) (.integer 10),
      mkSqlRow "s0" (.text (Text.utf8 "2023-11-14T23:13:30+01:00")) (.integer 20),
      mkSqlRow "s0" (.text (Text.utf8 "2023-11-14T17:13:50-05:00")) (.integer 40) ]

private def obsPairList (obs : List (Observation Instant Int)) : List (Int × Int) :=
  obs.map fun o => (o.timestamp.ticks, o.value)

private theorem obsPairList_injective : Function.Injective obsPairList := by
  intro a b h
  induction a generalizing b with
  | nil => cases b <;> simp [obsPairList] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [obsPairList] at h
    | cons y ys =>
      simp only [obsPairList, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      rcases x with ⟨⟨xt⟩, xv⟩
      rcases y with ⟨⟨yt⟩, yv⟩
      dsimp at h
      obtain ⟨⟨rfl, rfl⟩, htail⟩ := h
      exact congrArg _ (ih htail)

private theorem packed_option_eq_of_toList {T V : Type*}
    {a b : Option (PackedSeries T V)} (h : a.map PackedSeries.toList = b.map PackedSeries.toList) :
    a = b := by
  cases a <;> cases b <;> simp at h ⊢
  exact PackedSeries.toList_injective h

/-- All five typed relational format tables decode via `ExplicitColumnSpec` to the exact same
canonical `PackedSeries Instant Int`. -/
theorem cross_format_tables_decode_same_series :
    (parquetSpec.decoder .rejectInvalid).decode? parquetTable = some targetSparsePacked ∧
    (arrowSpec.decoder .rejectInvalid).decode? arrowTable = some targetSparsePacked ∧
    (featherV1Spec.decoder .rejectInvalid).decode? featherV1Table = some targetSparsePacked ∧
    sqliteUnixOrderedDecoder.decode? sqliteUnixRows = some targetSparsePacked ∧
    sqliteIsoOrderedDecoder.decode? sqliteIsoRows = some targetSparsePacked := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact packed_option_eq_of_toList rfl
  · exact packed_option_eq_of_toList rfl
  · exact packed_option_eq_of_toList rfl
  · exact packed_option_eq_of_toList rfl
  · apply packed_option_eq_of_toList
    have hpairs :
        ((sqliteIsoOrderedDecoder.decode? sqliteIsoRows).map PackedSeries.toList).map obsPairList =
          (Option.map PackedSeries.toList (some targetSparsePacked)).map obsPairList := by
      exact decide_eq_true_eq.mp (by decide +kernel)
    cases h1 : (sqliteIsoOrderedDecoder.decode? sqliteIsoRows).map PackedSeries.toList with
    | none => simp [h1] at hpairs
    | some xs =>
      simp only [h1, Option.map_some, Option.some.injEq] at hpairs ⊢
      exact obsPairList_injective hpairs

/-- Columnar `AlignedColumns` storage agrees identically with row-oriented `Table` decoding. -/
example :
    (parquetSpec.alignedDecoder .rejectInvalid).decode? (AlignedColumns.ofRows parquetTable) =
      some targetSparsePacked := by
  rw [ExplicitColumnSpec.alignedDecoder_ofRows]
  exact cross_format_tables_decode_same_series.1

/-- Explicit `RowId` ordering witness (`Fin 3 ≃ Fin 3`) decodes a keyed table directly to
`targetSparseSeries`. -/
example :
    parquetSpec.decodeOrderedRows (Equiv.refl (Fin 3)) (fun i => parquetTable.get i) =
      some targetSparseSeries := by
  have h :
      (parquetSpec.decodeOrderedRows (Equiv.refl (Fin 3)) (fun i => parquetTable.get i)).map
        PackedSeries.ofSeries = some targetSparsePacked :=
    packed_option_eq_of_toList rfl
  cases hdec : parquetSpec.decodeOrderedRows (Equiv.refl (Fin 3)) (fun i => parquetTable.get i) with
  | none => simp [hdec] at h
  | some s =>
    rw [hdec, Option.map_some] at h
    have heq := Option.some.inj h
    congr 1
    apply congrArg Series.mk
    funext i
    have hlist : s.toList = targetSparseSeries.toList := congrArg PackedSeries.toList heq
    have hget : s.toList[i.val]'(by simp [Series.toList]) =
        targetSparseSeries.toList[i.val]'(by simp [Series.toList]) := by
      simp [hlist]
    exact by
      fin_cases i <;> simpa [Series.toList, targetSparseSeries, toNanoseconds] using hget

/-! ## 2. Meaningful rejections: null cells, wall-clock columns, unordered SQL, non-affinity -/

/-- A Parquet table with a null timestamp cell is rejected strictly, while `dropInvalid` drops
only the null row and preserves order. -/
private def parquetWithNull : Table (id : SensorCol → SensorCol) (sensorCell (Option Int64)) :=
  [ mkSensorRow "s0" (some 1700000000000) (some 10),
    mkSensorRow "s0" none (some 20),
    mkSensorRow "s0" (some 1700000030000) (some 40) ]

example : (parquetSpec.decoder .rejectInvalid).decode? parquetWithNull = none := rfl

example :
    ((parquetSpec.decoder .dropInvalid).decode? parquetWithNull).map PackedSeries.toList =
      some [⟨⟨1700000000000000000⟩, 10⟩, ⟨⟨1700000030000000000⟩, 40⟩] := rfl

/-- Unzoned / wall-clock Arrow / Feather V2 metadata (`timezone = none`) is rejected as an
instant column rather than silently coerced to UTC. -/
private def arrowWallClockSpec :
    ExplicitColumnSpec (id : SensorCol → SensorCol) (sensorCell (Option Int64)) Instant Int where
  timeCol := .ts
  valueCol := .reading
  decodeTime := Arrow.decodeCell? .anyNonEmpty (Arrow.localClock .microsecond)
  decodeValue := id

example : (arrowWallClockSpec.decoder .rejectInvalid).decode? arrowTable = none := rfl

/-- Unordered SQLite query results (`ResultRows.bag` and `ResultRows.relation`) are rejected by
the ordering gate. -/
example :
    sqliteUnixOrderedDecoder.decode?
      (.bag (Multiset.ofList [mkSqlRow "s0" (.integer 1700000000) (.integer 10)])) = none ∧
    sqliteUnixOrderedDecoder.decode?
      (.relation {mkSqlRow "s0" (.integer 1700000000) (.integer 10)}) = none :=
  ⟨rfl, rfl⟩

/-- SQLite does not coerce numeric `TEXT` to `INTEGER` under `.unixSecondsInt64`. -/
example :
    sqliteUnixOrderedDecoder.decode?
      (.ordered [mkSqlRow "s0" (.text (Text.utf8 "1700000000")) (.integer 10)]) = none :=
  rfl

/-! ## 3. Comparing Explicit, Implicit, TickIndex, and Delta encodings + `Grid` agreement -/

private def denseValues : Fin 3 → Int := ![10, 20, 30]

/-- Dense 3-tick nanosecond series from `tenSecSchedule`, delegated to `tenSecSchedule.toNanoGrid`. -/
private def denseNanoSeries : Series 3 Int Int :=
  toEpochNanos (tenSecSchedule.ofSchedule denseValues)

private def denseNanoPacked : PackedSeries Int Int :=
  PackedSeries.ofSeries denseNanoSeries

/-- Value-only table for `ImplicitTimeSpec.uniform`. -/
private def denseImplicitTable : Table (id : Unit → Unit) (oneColCell Int) :=
  [mkOneColRow 10, mkOneColRow 20, mkOneColRow 30]

private def denseImplicitSpec :
    ImplicitTimeSpec (id : Unit → Unit) (oneColCell Int) Int Int :=
  ImplicitTimeSpec.uniform () (fun c => some c)
    tenSecSchedule.toNanoGrid.origin tenSecSchedule.toNanoGrid.step

/-- Explicit tick-index table for `TickIndexSpec.uniformNat` (dense `[0, 1, 2]` vs sparse `[0, 1, 3]`). -/
private def tickNatSpec :
    TickIndexSpec (id : TwoCol → TwoCol) (twoColCell Nat Int) Nat Int Int :=
  TickIndexSpec.uniformNat .first .second (fun c => some c) (fun c => some c)
    tenSecSchedule.toNanoGrid.origin tenSecSchedule.toNanoGrid.step

private def denseTickTable : Table (id : TwoCol → TwoCol) (twoColCell Nat Int) :=
  [mkTwoColRow 0 10, mkTwoColRow 1 20, mkTwoColRow 2 30]

private def sparseTickTable : Table (id : TwoCol → TwoCol) (twoColCell Nat Int) :=
  [mkTwoColRow 0 10, mkTwoColRow 1 20, mkTwoColRow 3 40]

/-- Additive delta tables for `DeltaSpec` (`0` followed by nanosecond gaps). -/
private def nanoDeltaSpec :
    DeltaSpec (id : TwoCol → TwoCol) (twoColCell Int Int) Int Int Int :=
  DeltaSpec.canonical some some tenSecSchedule.toNanoGrid.origin (· + ·)

private def denseDeltaTable : Table (id : TwoCol → TwoCol) (twoColCell Int Int) :=
  [mkTwoColRow 0 10, mkTwoColRow 10000000000 20, mkTwoColRow 10000000000 30]

private def sparseDeltaTable : Table (id : TwoCol → TwoCol) (twoColCell Int Int) :=
  [mkTwoColRow 0 10, mkTwoColRow 10000000000 20, mkTwoColRow 20000000000 40]

/-- On a dense complete schedule, `ImplicitTimeSpec.uniform`, `TickIndexSpec.uniformNat`, and
`DeltaSpec` all decode to the exact same `PackedSeries` as `Datetime.TickSchedule.ofSchedule`
(via the `Relational.Encoding.Grid` and `Datetime` grid agreement theorems). -/
theorem dense_representations_agree :
    (denseImplicitSpec.decoder .rejectInvalid).decode? denseImplicitTable = some denseNanoPacked ∧
    (tickNatSpec.decoder .rejectInvalid).decode? denseTickTable = some denseNanoPacked ∧
    (nanoDeltaSpec.decoder .rejectInvalid).decode? denseDeltaTable = some denseNanoPacked := by
  have hdense : denseNanoSeries = tenSecSchedule.toNanoGrid.expandSeries denseValues :=
    tenSecSchedule.toEpochNanos_ofSchedule denseValues
  refine ⟨?_, ?_, ?_⟩
  · have h := ImplicitTimeSpec.uniform_decode_total
      (valueCol := ()) (value := (id : oneColCell Int () → Int))
      (g := tenSecSchedule.toNanoGrid.toTickGrid) denseImplicitTable
    refine h.trans (congrArg some ?_)
    simp only [denseNanoPacked, hdense]
    refine congrArg PackedSeries.ofSeries
      (congrArg tenSecSchedule.toNanoGrid.toTickGrid.expandSeries ?_)
    funext i
    fin_cases i <;> rfl
  · have h := TickIndexSpec.uniformNat_decode_total
      (tickCol := TwoCol.first) (valueCol := TwoCol.second)
      (tick := (id : twoColCell Nat Int TwoCol.first → Nat))
      (value := (id : twoColCell Nat Int TwoCol.second → Int))
      (g := tenSecSchedule.toNanoGrid.toTickGrid) denseTickTable
    refine h.trans (congrArg some ?_)
    simp only [denseNanoPacked, hdense]
    refine congrArg PackedSeries.ofSeries ?_
    apply congrArg₂ Series.ofColumns
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  · have hgap := DeltaSpec.decode_gapSchedule nanoDeltaSpec
      (tenSecSchedule.toNanoGrid.toGapSchedule 2) denseValues denseDeltaTable
      rfl rfl rfl (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
    rw [hgap, PosTickGrid.toGapSchedule_expandSeries, ← hdense]
    rfl

/-- On the sparse series with missing tick `2`, `ImplicitTimeSpec.uniform` cannot match the
schedule, whereas `TickIndexSpec.uniformNat`, `DeltaSpec` (matching `selectGapSchedule`), and
all five format `ExplicitColumnSpec` tables agree identically. -/
private def targetSparseNanoPacked : PackedSeries Int Int :=
  targetSparsePacked.mapTime epochNanos

theorem sparse_representations_compare :
    ¬ MatchesSchedule denseImplicitSpec.timeAt targetSparseNanoPacked ∧
    (tickNatSpec.decoder .rejectInvalid).decode? sparseTickTable = some targetSparseNanoPacked ∧
    (nanoDeltaSpec.decoder .rejectInvalid).decode? sparseDeltaTable = some targetSparseNanoPacked ∧
    ((parquetSpec.decoder .rejectInvalid).mapTime epochNanos).decode? parquetTable =
      some targetSparseNanoPacked := by
  have hsparseNano :
      toEpochNanos targetSparseSeries =
        tenSecSchedule.toNanoGrid.expandSparseSeries sparseTicks sparseValues := by
    apply congrArg Series.mk
    funext i
    fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := h ⟨2, by decide⟩
    change (1700000030000000000 : Int) = 1700000020000000000 at h2
    omega
  · have h := TickIndexSpec.uniformNat_decode_total
      (tickCol := TwoCol.first) (valueCol := TwoCol.second)
      (tick := (id : twoColCell Nat Int TwoCol.first → Nat))
      (value := (id : twoColCell Nat Int TwoCol.second → Int))
      (g := tenSecSchedule.toNanoGrid.toTickGrid) sparseTickTable
    refine h.trans (congrArg some ?_)
    change PackedSeries.ofSeries _ = PackedSeries.ofSeries (toEpochNanos targetSparseSeries)
    rw [hsparseNano]
    refine congrArg PackedSeries.ofSeries ?_
    apply congrArg₂ tenSecSchedule.toNanoGrid.toTickGrid.expandSparseSeries
    · funext i
      fin_cases i <;> rfl
    · funext i
      fin_cases i <;> rfl
  · have hgap := DeltaSpec.decode_gapSchedule nanoDeltaSpec
      (tenSecSchedule.toNanoGrid.selectGapSchedule sparseTicks sparseTicks_strictMono)
      sparseValues sparseDeltaTable
      rfl rfl rfl (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> rfl)
    rw [hgap, PosTickGrid.selectGapSchedule_expandSeries]
    congr 1
    change PackedSeries.ofSeries _ = PackedSeries.ofSeries (toEpochNanos targetSparseSeries)
    rw [hsparseNano]
  · change ((parquetSpec.decoder .rejectInvalid).decode? parquetTable).map
      (PackedSeries.mapTime epochNanos) = some targetSparseNanoPacked
    rw [cross_format_tables_decode_same_series.1]
    rfl

/-! ## 4. Missing tick vs irregular timestamps, exact vs lossy bins, and no coalescing -/

/-- The sparse series omits tick `2` (so it is not contiguous and its second gap `20s > 10s`),
yet every timestamp lies exactly on `tenSecSchedule`, so `discretizeExact?` succeeds and
`discretize` is lossless (zero residual). -/
theorem missing_tick_is_noncontiguous_yet_exact :
    ¬ IsContiguousTicks sparseTicks ∧
    tenSecSchedule.toNanoGrid.step <
      Operations.forwardDiff (toEpochNanos targetSparseSeries).timestamps ⟨1, by decide⟩ ∧
    tenSecSchedule.discretizeExact? targetSparseSeries = some sparseSecSeries ∧
    toNanoseconds (tenSecSchedule.discretize targetSparseSeries) = targetSparseSeries := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h ⟨1, by decide⟩
    simp [sparseTicks, Operations.segmentLeft, Operations.segmentRight] at h1
  · decide
  · change (traverseFinOption _).map _ = some sparseSecSeries
    have htr : traverseFinOption (fun i => tenSecSchedule.exactIndexOf? (targetSparseSeries.timestamps i)) =
        some (fun i => (sparseTicks i : Int)) := by
      have h0 : tenSecSchedule.exactIndexOf? (targetSparseSeries.timestamps 0) = some 0 := by decide
      have h1 : tenSecSchedule.exactIndexOf? (targetSparseSeries.timestamps (Fin.succ 0)) = some 1 := by
        decide
      have h2 : tenSecSchedule.exactIndexOf? (targetSparseSeries.timestamps (Fin.succ 0).succ) = some 3 := by
        decide
      simp only [traverseFinOption, h0, h1, h2]
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [htr, Option.map_some]
    rfl
  · apply congrArg Series.mk
    funext i
    fin_cases i <;> rfl

/-- Irregular off-grid millisecond observations decoded from a Parquet table:
`1700000000.200s ↦ 10`, `1700000000.900s ↦ 20`, `1700000013.500s ↦ 40`.
Notice observations 0 and 1 both fall inside bin `0 = [1700000000s, 1700000010s)`. -/
private def irregularParquetTable :
    Table (id : SensorCol → SensorCol) (sensorCell (Option Int64)) :=
  [ mkSensorRow "s0" (some 1700000000200) (some 10),
    mkSensorRow "s0" (some 1700000000900) (some 20),
    mkSensorRow "s0" (some 1700000013500) (some 40) ]

private def irregularSeries : Series 3 Instant Int :=
  Series.ofColumns
    ![⟨1700000000200000000⟩, ⟨1700000000900000000⟩, ⟨1700000013500000000⟩]
    ![10, 20, 40]

theorem irregular_parquet_decodes :
    (parquetSpec.decoder .rejectInvalid).decode? irregularParquetTable =
      some (PackedSeries.ofSeries irregularSeries) :=
  packed_option_eq_of_toList rfl

/-- Off-grid irregular timestamps are lossy under `tenSecSchedule`:
1. `discretizeExact?` returns `none`,
2. `Datetime.TickSchedule.discretize` agrees identically with both `toNanoGrid.discretizeIntTime`
   and `toSecondsGrid.discretizeRealTime` (using `Datetime`'s shared `Grid` bridge),
3. Same-bin observations `0` and `1` are **never coalesced**: length stays `3`, values stay
   `![10, 20, 40]`, snapped timestamps collide at `1700000000s`, and `Operations.forwardSlope?`
   at index `0` returns `none`. -/
theorem irregular_lossy_and_no_coalescing :
    tenSecSchedule.discretizeExact? irregularSeries = none ∧
    toEpochNanos (tenSecSchedule.discretize irregularSeries) =
      tenSecSchedule.toNanoGrid.discretizeIntTime (toEpochNanos irregularSeries) ∧
    tenSecSchedule.toSecondsGrid.discretizeRealTime (toEpochSeconds irregularSeries) =
      toEpochSeconds (tenSecSchedule.discretize irregularSeries) ∧
    (tenSecSchedule.discretize irregularSeries).timestamps =
      ![⟨1700000000⟩, ⟨1700000000⟩, ⟨1700000010⟩] ∧
    (tenSecSchedule.discretize irregularSeries).values = ![10, 20, 40] ∧
    Operations.forwardSlope?
      (toEpochSeconds (tenSecSchedule.discretize irregularSeries)).timestamps
      ((tenSecSchedule.discretize irregularSeries).mapValue (Int.cast : Int → ℝ)).values 0 =
      none := by
  have hts :
      (tenSecSchedule.discretize irregularSeries).timestamps =
        ![⟨1700000000⟩, ⟨1700000000⟩, ⟨1700000010⟩] := by
    funext i
    fin_cases i <;> decide
  refine ⟨?_, tenSecSchedule.toEpochNanos_discretize irregularSeries,
    tenSecSchedule.toSecondsGrid_discretizeRealTime_toEpochSeconds irregularSeries,
    hts, rfl, ?_⟩
  · have h0 : tenSecSchedule.exactIndexOf? (irregularSeries.timestamps 0) = none := by decide
    change (traverseFinOption _).map _ = none
    unfold traverseFinOption
    dsimp only
    rw [h0]
    rfl
  · rw [Operations.forwardSlope?_eq_none_iff]
    change epochSeconds ((tenSecSchedule.discretize irregularSeries).timestamps (Operations.segmentRight 0)) =
      epochSeconds ((tenSecSchedule.discretize irregularSeries).timestamps (Operations.segmentLeft 0))
    rw [hts]
    rfl

/-- Floor-discretizing the irregular series admits any function fitting the original
observations into `Data.TimeSeries.candidates` with time budget `tenSecSchedule.stepBudget`
(`Datetime.TickSchedule.discretize_mem_candidates`). -/
example :
    (fun _ : ℝ => (25 : ℝ)) ∈
      candidates (Datetime.errorModel (Int.cast : Int → ℝ))
        (tenSecSchedule.discretize irregularSeries)
        (fun times => times = (toEpochSeconds irregularSeries).timestamps)
        ⟨tenSecSchedule.stepBudget, 15⟩ := by
  refine tenSecSchedule.discretize_mem_candidates irregularSeries (Int.cast : Int → ℝ)
    (f := fun _ : ℝ => (25 : ℝ))
    (validTimes := fun times => times = (toEpochSeconds irregularSeries).timestamps)
    rfl (eligible := fun _ _ => True) trivial (valueBudget := 15) (fun i => ?_)
  change (↑(nndist (25 : ℝ) ((irregularSeries.values i) : ℝ)) : ℝ) ≤ (15 : ℝ)
  fin_cases i <;> norm_num [irregularSeries, Series.values, Series.ofColumns, Real.dist_eq]

end Silmaril.Data.TimeSeries.Integration.Examples
