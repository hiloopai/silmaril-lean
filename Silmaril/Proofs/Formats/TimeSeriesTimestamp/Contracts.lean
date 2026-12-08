module

public import Silmaril.Formats.TimeSeriesTimestamp.Defs
import Silmaril.Formats.ColumnarTimestamp.Thms
import Silmaril.Formats.DatetimeInterop.Thms
import Silmaril.Formats.ISO8601.UTCText.Thms
import Silmaril.Numeric.Timestamp.Thms

/-! Proofs for `Silmaril.Formats.TimeSeriesTimestamp.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.TimeSeriesTimestamp

open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.UnixRepresentation (CivilTime)
open Silmaril.Formats.ColumnarTimestamp (LocalDateTime)
open Silmaril.Formats.TimeSeriesTimestamp
open Silmaril.Relational
open Silmaril.SQLite.Relational (SqlValue Text)

private theorem instant_denote (instant : Instant) : instant.denote = instant := by
  cases instant
  simp [Ticks.denote, TickUnit.nanosecondsPerTick]

/-! ## Column helpers -/

theorem decodeColumnAux_length {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {start : Nat} {cells : List Cell} {instants : List Instant}
    (h : decodeColumnAux decode start cells = .ok instants) :
    instants.length = cells.length := by
  induction cells generalizing start instants with
  | nil =>
    simp [decodeColumnAux] at h
    subst h; rfl
  | cons cell rest ih =>
    simp only [decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hd : decode cell with
    | error e => simp [hd, Except.mapError] at h
    | ok inst =>
      simp only [hd, Except.mapError] at h
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e => simp [ht] at h
      | ok tail =>
        simp only [ht, Except.ok.injEq] at h
        subst h
        simp [ih ht]

theorem decodeColumnAux_getElem {Cell : Type*} {decode : Cell → Except DecodeError Instant}
    {start : Nat} {cells : List Cell} {instants : List Instant}
    (h : decodeColumnAux decode start cells = .ok instants) :
    ∀ (i : Nat) (hi : i < cells.length),
      decode cells[i] = .ok (instants[i]'(by rw [decodeColumnAux_length h]; exact hi)) := by
  induction cells generalizing start instants with
  | nil => intro i hi; cases hi
  | cons cell rest ih =>
    simp only [decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    cases hd : decode cell with
    | error e => simp [hd, Except.mapError] at h
    | ok inst =>
      simp only [hd, Except.mapError] at h
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e => simp [ht] at h
      | ok tail =>
        simp only [ht, Except.ok.injEq] at h
        subst h
        intro i hi
        cases i with
        | zero => exact hd
        | succ j => exact ih ht j (Nat.lt_of_succ_lt_succ hi)

theorem decodeColumnAux_toOption {Cell : Type*} (decode : Cell → Except DecodeError Instant)
    (start : Nat) (cells : List Cell) :
    (decodeColumnAux decode start cells).toOption =
      decodeColumn? (fun c => (decode c).toOption) cells := by
  unfold decodeColumn?
  induction cells generalizing start with
  | nil => rfl
  | cons cell rest ih =>
    simp only [decodeColumnAux, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases hd : decode cell with
    | error e => simp [Except.mapError, Except.toOption]
    | ok inst =>
      simp only [Except.mapError, Except.toOption]
      specialize ih (start + 1)
      cases ht : decodeColumnAux decode (start + 1) rest with
      | error e =>
        simp only [ht, Except.toOption] at ih ⊢
        rw [← ih]
        rfl
      | ok tail =>
        simp only [ht, Except.toOption] at ih ⊢
        rw [← ih]
        rfl

theorem decodeAlignedColumn_ofRows {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Except DecodeError Instant) :
    decodeAlignedColumn (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn table timeCol decode := by
  unfold decodeAlignedColumn decodeTableColumn decodeColumn AlignedColumns.ofRows
  suffices ∀ start, decodeColumnAux decode start (table.map fun row => row timeCol) =
      decodeColumnAux (fun row => decode (row timeCol)) start table from this 0
  intro start
  induction table generalizing start with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, decodeColumnAux, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases decode (row timeCol) with
    | error e => rfl
    | ok inst =>
      simp only [Except.mapError]
      rw [ih (start + 1)]

theorem decodeAlignedColumn?_ofRows {I Kind : Type*} {kind : I → Kind} {Cell : Kind → Type*}
    (table : Relational.Table kind Cell) (timeCol : I)
    (decode : Cell (kind timeCol) → Option Instant) :
    decodeAlignedColumn? (AlignedColumns.ofRows table) timeCol decode =
      decodeTableColumn? table timeCol decode := by
  unfold decodeAlignedColumn? decodeTableColumn? decodeColumn? AlignedColumns.ofRows
  induction table with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.mapM_cons, Bind.bind, Option.bind, Pure.pure]
    cases decode (row timeCol) with
    | none => rfl
    | some inst => simp [ih]

/-! ## Parquet laws -/

theorem parquet_encodeInt64_eq_ok_iff {descriptor : Parquet.Descriptor}
    {instant : Instant} {payload : Int64} :
    Parquet.encodeInt64 descriptor instant = .ok payload ↔
      descriptor.isAdjustedToUTC = true ∧
        Silmaril.Formats.DatetimeInterop.decode descriptor.unit payload = instant := by
  unfold Parquet.encodeInt64
  cases h : descriptor.isAdjustedToUTC
  · simp
  · simp only [↓reduceIte, true_and]
    cases he : Silmaril.Formats.DatetimeInterop.encode descriptor.unit instant with
    | error e =>
      simp only [Except.mapError, reduceCtorEq, false_iff]
      intro hdec
      have hok := Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mpr hdec
      rw [he] at hok
      cases hok
    | ok p =>
      simp only [Except.mapError, Except.ok.injEq]
      constructor
      · intro hp
        subst hp
        exact Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mp he
      · intro hdec
        have hok := Silmaril.Formats.DatetimeInterop.encode_eq_ok_iff.mpr hdec
        rw [he] at hok
        exact Except.ok.inj hok

theorem parquet_decodeCell_encodeCell {descriptor : Parquet.Descriptor}
    {instant : Instant} {cell : Option Int64}
    (h : Parquet.encodeCell descriptor instant = .ok cell) :
    Parquet.decodeCell descriptor cell = .ok instant := by
  unfold Parquet.encodeCell at h
  cases he : Parquet.encodeInt64 descriptor instant with
  | error e => simp [he, Except.map] at h
  | ok payload =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨hadj, hdec⟩ := parquet_encodeInt64_eq_ok_iff.mp he
    simp [Parquet.decodeCell, hadj, hdec]

theorem parquet_encodeCell_decodeCell {descriptor : Parquet.Descriptor}
    {cell : Option Int64} {instant : Instant}
    (h : Parquet.decodeCell descriptor cell = .ok instant) :
    Parquet.encodeCell descriptor instant = .ok cell := by
  unfold Parquet.decodeCell at h
  cases hadj : descriptor.isAdjustedToUTC
  · simp [hadj] at h
  · simp only [hadj, ↓reduceIte] at h
    cases cell with
    | none => simp at h
    | some payload =>
      simp only [Except.ok.injEq] at h
      have he : Parquet.encodeInt64 descriptor instant = .ok payload :=
        parquet_encodeInt64_eq_ok_iff.mpr ⟨hadj, h⟩
      simp [Parquet.encodeCell, he, Except.map]

theorem parquet_encodeCell_succeeds_iff (descriptor : Parquet.Descriptor) (instant : Instant) :
    (∃ cell, Parquet.encodeCell descriptor instant = .ok cell) ↔
      descriptor.isAdjustedToUTC = true ∧
        let scale := descriptor.unit.tickUnit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt := by
  unfold Parquet.encodeCell Parquet.encodeInt64
  cases hadj : descriptor.isAdjustedToUTC
  · simp [Except.map]
  · simp only [↓reduceIte, true_and]
    rw [← Silmaril.Formats.DatetimeInterop.encode_succeeds_iff descriptor.unit instant]
    constructor
    · rintro ⟨cell, hc⟩
      cases he : Silmaril.Formats.DatetimeInterop.encode descriptor.unit instant with
      | error e => simp [he, Except.mapError, Except.map] at hc
      | ok p => exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨some p, by simp [hp, Except.mapError, Except.map]⟩

theorem parquet_encodeInt64_precisionLoss_iff {descriptor : Parquet.Descriptor}
    (hadj : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    Parquet.encodeInt64 descriptor instant = .error (.conversion .precisionLoss) ↔
      instant.ticks % descriptor.unit.tickUnit.nanosecondsPerTick ≠ 0 := by
  have h1 := Silmaril.Formats.ColumnarTimestamp.toInt64_eq_precisionLoss_iff
    (target := descriptor.unit.tickUnit) instant
  rw [instant_denote] at h1
  unfold Parquet.encodeInt64
  rw [hadj]
  simp only [↓reduceIte]
  change (Except.mapError EncodeError.conversion
    (instant.toInt64 descriptor.unit.tickUnit) = .error (.conversion .precisionLoss)) ↔ _
  rw [← h1]
  cases instant.toInt64 descriptor.unit.tickUnit with
  | ok p => simp [Except.mapError]
  | error e => simp [Except.mapError]

theorem parquet_encodeInt64_outOfRange_iff {descriptor : Parquet.Descriptor}
    (hadj : descriptor.isAdjustedToUTC = true) (instant : Instant) :
    let scale := descriptor.unit.tickUnit.nanosecondsPerTick
    Parquet.encodeInt64 descriptor instant = .error (.conversion .outOfRange) ↔
      instant.ticks % scale = 0 ∧
        ¬ (Int64.minValue.toInt ≤ instant.ticks / scale ∧
           instant.ticks / scale ≤ Int64.maxValue.toInt) := by
  have h1 := Silmaril.Formats.ColumnarTimestamp.toInt64_eq_outOfRange_iff
    (target := descriptor.unit.tickUnit) instant
  simp only [instant_denote] at h1
  unfold Parquet.encodeInt64
  rw [hadj]
  simp only [↓reduceIte]
  change (Except.mapError EncodeError.conversion
    (instant.toInt64 descriptor.unit.tickUnit) = .error (.conversion .outOfRange)) ↔ _
  rw [← h1]
  cases instant.toInt64 descriptor.unit.tickUnit with
  | ok p => simp [Except.mapError]
  | error e => simp [Except.mapError]

theorem parquet_decodeTicks_ofInt64 (descriptor : Parquet.Descriptor) (payload : Int64) :
    Parquet.decodeTicks descriptor (some (descriptor.decode payload)) =
      Parquet.decodeCell descriptor (some payload) := by
  unfold Parquet.decodeTicks Parquet.decodeCell
  cases hadj : descriptor.isAdjustedToUTC
  · rfl
  · simp [Silmaril.Formats.DatetimeInterop.decode, Silmaril.Formats.DatetimeInterop.metadata,
      Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode, Ticks.denote, Ticks.ofInt64]
    rfl

theorem parquet_decodeLocalDateTime_toTicks? {descriptor : Parquet.Descriptor}
    {cell : Option Int64} {dt : LocalDateTime}
    (h : Parquet.decodeLocalDateTime descriptor cell = .ok dt) :
    ∃ localTicks, Parquet.decodeLocalCell descriptor cell = .ok localTicks ∧
      dt.toTicks? = some localTicks := by
  unfold Parquet.decodeLocalDateTime at h
  cases hl : Parquet.decodeLocalCell descriptor cell with
  | error e => simp [hl, Except.map] at h
  | ok localTicks =>
    simp only [hl, Except.map, Except.ok.injEq] at h
    subst h
    refine ⟨localTicks, rfl, ?_⟩
    simpa [Ticks.denote, TickUnit.nanosecondsPerTick] using
      Silmaril.Formats.ColumnarTimestamp.LocalDateTime.toTicks?_ofTicks localTicks

/-! ## Arrow / Feather V2 laws -/

theorem arrow_decodeCell_utcOnly_rejects {unit : TickUnit} {tz : String}
    (hne : tz ≠ "") (hutc : tz ≠ "UTC") (cell : Option Int64) :
    Arrow.decodeCell .utcOnly ⟨unit, some tz⟩ cell = .error (.unsupportedTimezone tz) := by
  have h1 : (tz != "") = true := bne_iff_ne.mpr hne
  have h2 : (tz == "UTC") = false := beq_false_of_ne hutc
  simp [Arrow.decodeCell, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation,
    Option.filter_some, h1, h2, Bind.bind, Except.bind]

theorem arrow_decodeCell_anyNonEmpty_zone_invariant {unit : TickUnit} {tz₁ tz₂ : String}
    (h₁ : tz₁ ≠ "") (h₂ : tz₂ ≠ "") (cell : Option Int64) :
    Arrow.decodeCell .anyNonEmpty ⟨unit, some tz₁⟩ cell =
      Arrow.decodeCell .anyNonEmpty ⟨unit, some tz₂⟩ cell := by
  have hb₁ : (tz₁ != "") = true := bne_iff_ne.mpr h₁
  have hb₂ : (tz₂ != "") = true := bne_iff_ne.mpr h₂
  simp [Arrow.decodeCell, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation,
    Option.filter_some, hb₁, hb₂, Bind.bind, Except.bind]

theorem arrow_checkInstant_iff_checkEncode (policy : TimezonePolicy) (metadata : Arrow.Metadata)
    (tz : String) :
    Arrow.checkInstantMetadata policy metadata = .ok tz ↔
      Arrow.checkEncodeMetadata policy metadata = .ok tz := by
  unfold Arrow.checkInstantMetadata Arrow.checkEncodeMetadata
  cases metadata.timezoneAnnotation with
  | none => simp
  | some s =>
    cases policy with
    | anyNonEmpty => simp
    | utcOnly =>
      by_cases h : (s == "UTC") = true <;> simp [h]

theorem arrow_encodeInt64_eq_ok_iff {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {instant : Instant} {payload : Int64} :
    Arrow.encodeInt64 policy metadata instant = .ok payload ↔
      (∃ tz, Arrow.checkInstantMetadata policy metadata = .ok tz) ∧
        (Ticks.ofInt64 .utcInstant metadata.unit payload).denote = instant := by
  unfold Arrow.encodeInt64
  simp only [Bind.bind, Except.bind]
  cases hc : Arrow.checkEncodeMetadata policy metadata with
  | error e =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨tz, htz⟩, _⟩
    have := (arrow_checkInstant_iff_checkEncode policy metadata tz).mp htz
    rw [hc] at this
    cases this
  | ok tz =>
    have htz : Arrow.checkInstantMetadata policy metadata = .ok tz :=
      (arrow_checkInstant_iff_checkEncode policy metadata tz).mpr hc
    constructor
    · intro h
      refine ⟨⟨tz, htz⟩, ?_⟩
      cases ht : instant.toInt64 metadata.unit with
      | error e => simp [ht, Except.mapError] at h
      | ok p =>
        simp only [ht, Except.mapError, Except.ok.injEq] at h
        subst h
        have hden := Ticks.toInt64_eq_ok_iff.mp ht
        rw [instant_denote] at hden
        exact hden.symm
    · rintro ⟨_, hdec⟩
      have ht : instant.toInt64 metadata.unit = .ok payload := by
        apply Ticks.toInt64_eq_ok_iff.mpr
        rw [instant_denote]
        exact hdec.symm
      simp [ht, Except.mapError]

theorem arrow_decodeCell_encodeCell {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {instant : Instant} {cell : Option Int64}
    (h : Arrow.encodeCell policy metadata instant = .ok cell) :
    Arrow.decodeCell policy metadata cell = .ok instant := by
  unfold Arrow.encodeCell at h
  cases he : Arrow.encodeInt64 policy metadata instant with
  | error e => simp [he, Except.map] at h
  | ok payload =>
    simp only [he, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨⟨tz, htz⟩, hdec⟩ := arrow_encodeInt64_eq_ok_iff.mp he
    simp [Arrow.decodeCell, htz, hdec, Bind.bind, Except.bind]

theorem arrow_encodeCell_decodeCell {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {cell : Option Int64} {instant : Instant}
    (h : Arrow.decodeCell policy metadata cell = .ok instant) :
    Arrow.encodeCell policy metadata instant = .ok cell := by
  unfold Arrow.decodeCell at h
  simp only [Bind.bind, Except.bind] at h
  cases hc : Arrow.checkInstantMetadata policy metadata with
  | error e => simp [hc] at h
  | ok tz =>
    simp only [hc] at h
    cases cell with
    | none => simp at h
    | some payload =>
      simp only [Except.ok.injEq] at h
      have he : Arrow.encodeInt64 policy metadata instant = .ok payload :=
        arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, hc⟩, h⟩
      simp [Arrow.encodeCell, he, Except.map]

theorem arrow_encodeCell_succeeds_iff (policy : TimezonePolicy) (metadata : Arrow.Metadata)
    (instant : Instant) :
    (∃ cell, Arrow.encodeCell policy metadata instant = .ok cell) ↔
      (∃ tz, Arrow.checkInstantMetadata policy metadata = .ok tz) ∧
        let scale := metadata.unit.nanosecondsPerTick
        instant.ticks % scale = 0 ∧
          Int64.minValue.toInt ≤ instant.ticks / scale ∧
          instant.ticks / scale ≤ Int64.maxValue.toInt := by
  constructor
  · rintro ⟨cell, hcell⟩
    unfold Arrow.encodeCell at hcell
    cases he : Arrow.encodeInt64 policy metadata instant with
    | error e => simp [he, Except.map] at hcell
    | ok payload =>
      obtain ⟨htz, hdec⟩ := arrow_encodeInt64_eq_ok_iff.mp he
      refine ⟨htz, ?_⟩
      dsimp only
      have ht : instant.ticks = payload.toInt * metadata.unit.nanosecondsPerTick := by
        simpa [Ticks.denote, Ticks.ofInt64] using (congrArg Ticks.ticks hdec).symm
      have hpos : (0 : Int) < metadata.unit.nanosecondsPerTick := by
        cases metadata.unit <;> decide
      have hmod : instant.ticks % metadata.unit.nanosecondsPerTick = 0 := by
        rw [ht]; exact Int.mul_emod_left _ _
      have hdiv : instant.ticks / metadata.unit.nanosecondsPerTick = payload.toInt := by
        rw [ht]; exact Int.mul_ediv_cancel _ (Int.ne_of_gt hpos)
      rw [hdiv]
      exact ⟨hmod, Int64.le_toInt payload, Int64.toInt_le payload⟩
  · rintro ⟨⟨tz, htz⟩, hmod, hlo, hhi⟩
    let payload : Int64 := Int64.ofIntLE (instant.ticks / metadata.unit.nanosecondsPerTick) hlo hhi
    have hto : payload.toInt = instant.ticks / metadata.unit.nanosecondsPerTick :=
      Int64.toInt_ofIntLE
    have hdec : (Ticks.ofInt64 .utcInstant metadata.unit payload).denote = instant := by
      cases instant with
      | mk ticks =>
        apply congrArg Ticks.mk
        change payload.toInt * metadata.unit.nanosecondsPerTick = ticks
        rw [hto, Int.mul_comm]
        have := Int.mul_ediv_add_emod ticks metadata.unit.nanosecondsPerTick
        rw [hmod, Int.add_zero] at this
        exact this
    have he : Arrow.encodeInt64 policy metadata instant = .ok payload :=
      arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, htz⟩, hdec⟩
    exact ⟨some payload, by simp [Arrow.encodeCell, he, Except.map]⟩

theorem arrow_decodeCell_toParquet {policy : TimezonePolicy} {metadata : Arrow.Metadata}
    {unit : Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit} {input output : Int64} {tz : String}
    (htz : Arrow.checkInstantMetadata policy metadata = .ok tz)
    (hconv : metadata.toParquet unit input = .ok output) :
    Parquet.decodeCell (metadata.parquet unit) (some output) =
      Arrow.decodeCell policy metadata (some input) := by
  have hannot : metadata.timezoneAnnotation.isSome = true := by
    unfold Arrow.checkInstantMetadata at htz
    cases ha : metadata.timezoneAnnotation with
    | none => simp [ha] at htz
    | some _ => rfl
  have heq := (Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.toParquet_eq_ok_iff
    metadata unit).mp hconv
  simp only [Parquet.decodeCell, Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.parquet,
    hannot, ↓reduceIte, Arrow.decodeCell, htz, Bind.bind, Except.bind, Except.ok.injEq]
  apply congrArg Ticks.mk
  simpa [Silmaril.Formats.DatetimeInterop.decode, Silmaril.Formats.DatetimeInterop.metadata,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.parquet,
    Ticks.denote, Ticks.ofInt64] using heq.symm

theorem arrow_decodeCell_ofParquet {policy : TimezonePolicy}
    {unit : Silmaril.Formats.ColumnarTimestamp.Parquet.TimeUnit} {target : TickUnit}
    {input output : Int64}
    (hconv : (Parquet.utc unit).toArrow target input = .ok output) :
    Arrow.decodeCell policy ((Parquet.utc unit).arrow target) (some output) =
      Parquet.decodeCell (Parquet.utc unit) (some input) := by
  have htz : Arrow.checkInstantMetadata policy ((Parquet.utc unit).arrow target) = .ok "UTC" := by
    cases policy <;> rfl
  have heq := (Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.toArrow_eq_ok_iff
    (Parquet.utc unit) target).mp hconv
  unfold Arrow.decodeCell
  rw [htz]
  simp only [Bind.bind, Except.bind, Parquet.decodeCell, Parquet.utc,
    Silmaril.Formats.DatetimeInterop.metadata, ↓reduceIte, Except.ok.injEq]
  apply congrArg Ticks.mk
  simpa [Parquet.utc, Silmaril.Formats.DatetimeInterop.decode,
    Silmaril.Formats.DatetimeInterop.metadata,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode,
    Silmaril.Formats.ColumnarTimestamp.Parquet.Metadata.arrow,
    Ticks.denote, Ticks.ofInt64] using heq.symm

theorem arrow_decodeBindingCell_ofInt64 (policy : TimezonePolicy)
    (binding : Silmaril.Formats.Arrow.TimestampBatch.Binding) (payload : Int64) :
    Arrow.decodeBindingCell policy binding (some (binding.metadata.decode payload)) =
      Arrow.decodeCell policy binding.metadata (some payload) := by
  unfold Arrow.decodeBindingCell Arrow.decodeCell
  simp only [Bind.bind, Except.bind]
  cases Arrow.checkInstantMetadata policy binding.metadata with
  | error e => rfl
  | ok tz =>
    simp [Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.decode, Ticks.denote, Ticks.ofInt64]

theorem arrow_decodeLocalDateTime_toTicks? {metadata : Arrow.Metadata}
    {cell : Option Int64} {dt : LocalDateTime}
    (h : Arrow.decodeLocalDateTime metadata cell = .ok dt) :
    ∃ localTicks, Arrow.decodeLocalCell metadata cell = .ok localTicks ∧
      dt.toTicks? = some localTicks := by
  unfold Arrow.decodeLocalDateTime at h
  cases hl : Arrow.decodeLocalCell metadata cell with
  | error e => simp [hl, Except.map] at h
  | ok localTicks =>
    simp only [hl, Except.map, Except.ok.injEq] at h
    subst h
    refine ⟨localTicks, rfl, ?_⟩
    simpa [Ticks.denote, TickUnit.nanosecondsPerTick] using
      Silmaril.Formats.ColumnarTimestamp.LocalDateTime.toTicks?_ofTicks localTicks

/-! ## Feather V1 laws -/

theorem featherV1_toArrow_iff_toEncode (temporal : FeatherV1.Temporal) (metadata : Arrow.Metadata) :
    FeatherV1.toArrowMetadata temporal = .ok metadata ↔
      FeatherV1.toEncodeArrowMetadata temporal = .ok metadata := by
  unfold FeatherV1.toArrowMetadata FeatherV1.toEncodeArrowMetadata
  cases temporal with
  | timestamp unitCode tz =>
    cases h : FeatherV1.tickUnit? unitCode <;> simp [h]
  | date => simp
  | time _ => simp

theorem featherV1_decodeCell_noZone {policy : TimezonePolicy} {unitCode : Nat}
    (hu : unitCode ≤ 3) (cell : Option FeatherV1.Scalar) :
    FeatherV1.decodeCell policy (.timestamp unitCode "") cell = .error .wallClockNotInstant := by
  have hunit : ∃ u, FeatherV1.tickUnit? unitCode = some u := by
    match unitCode with
    | 0 => exact ⟨.second, rfl⟩
    | 1 => exact ⟨.millisecond, rfl⟩
    | 2 => exact ⟨.microsecond, rfl⟩
    | 3 => exact ⟨.nanosecond, rfl⟩
    | n + 4 => omega
  obtain ⟨u, htu⟩ := hunit
  simp [FeatherV1.decodeCell, FeatherV1.toArrowMetadata, htu, Arrow.checkInstantMetadata,
    Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.timezoneAnnotation, Bind.bind, Except.bind]

theorem featherV1_decodeCell_matches_arrow {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {metadata : Arrow.Metadata} (hm : FeatherV1.toArrowMetadata temporal = .ok metadata)
    (payload : Option Int64) :
    FeatherV1.decodeCell policy temporal (payload.map .int64) =
      Arrow.decodeCell policy metadata payload := by
  unfold FeatherV1.decodeCell Arrow.decodeCell
  simp only [hm, Bind.bind, Except.bind]
  cases Arrow.checkInstantMetadata policy metadata with
  | error e => rfl
  | ok tz =>
    cases payload <;> rfl

theorem featherV1_decodeCell_encodeCell {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {instant : Instant} {cell : Option FeatherV1.Scalar}
    (h : FeatherV1.encodeCell policy temporal instant = .ok cell) :
    FeatherV1.decodeCell policy temporal cell = .ok instant := by
  unfold FeatherV1.encodeCell at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hm : FeatherV1.toEncodeArrowMetadata temporal with
  | error e => simp [hm] at h
  | ok metadata =>
    simp only [hm] at h
    cases hp : Arrow.encodeInt64 policy metadata instant with
    | error e => simp [hp] at h
    | ok payload =>
      simp only [hp, Except.ok.injEq] at h
      subst h
      have hmd : FeatherV1.toArrowMetadata temporal = .ok metadata :=
        (featherV1_toArrow_iff_toEncode temporal metadata).mpr hm
      have hcell : Arrow.encodeCell policy metadata instant = .ok (some payload) := by
        simp [Arrow.encodeCell, hp, Except.map]
      have hdec := arrow_decodeCell_encodeCell hcell
      have hmatch := featherV1_decodeCell_matches_arrow (policy := policy) hmd (some payload)
      simpa using hmatch.trans hdec

theorem featherV1_encodeCell_decodeCell {policy : TimezonePolicy} {temporal : FeatherV1.Temporal}
    {cell : Option FeatherV1.Scalar} {instant : Instant}
    (h : FeatherV1.decodeCell policy temporal cell = .ok instant) :
    FeatherV1.encodeCell policy temporal instant = .ok cell := by
  unfold FeatherV1.decodeCell at h
  simp only [Bind.bind, Except.bind] at h
  cases hm : FeatherV1.toArrowMetadata temporal with
  | error e => simp [hm] at h
  | ok metadata =>
    simp only [hm] at h
    cases hc : Arrow.checkInstantMetadata policy metadata with
    | error e => simp [hc] at h
    | ok tz =>
      simp only [hc] at h
      cases cell with
      | none => simp at h
      | some s =>
        cases s with
        | int64 payload =>
          simp only [Except.ok.injEq] at h
          have hme : FeatherV1.toEncodeArrowMetadata temporal = .ok metadata :=
            (featherV1_toArrow_iff_toEncode temporal metadata).mp hm
          have hp : Arrow.encodeInt64 policy metadata instant = .ok payload :=
            arrow_encodeInt64_eq_ok_iff.mpr ⟨⟨tz, hc⟩, h⟩
          simp [FeatherV1.encodeCell, hme, hp, Bind.bind, Except.bind, Pure.pure, Except.pure]
        | _ => simp at h

theorem featherV1_decodeLocalCell_zoned {unitCode : Nat} {tz : String}
    (hu : unitCode ≤ 3) (htz : tz ≠ "") (cell : Option FeatherV1.Scalar) :
    FeatherV1.decodeLocalCell (.timestamp unitCode tz) cell = .error .instantNotWallClock := by
  have hunit : ∃ u, FeatherV1.tickUnit? unitCode = some u := by
    match unitCode with
    | 0 => exact ⟨.second, rfl⟩
    | 1 => exact ⟨.millisecond, rfl⟩
    | 2 => exact ⟨.microsecond, rfl⟩
    | 3 => exact ⟨.nanosecond, rfl⟩
    | n + 4 => omega
  obtain ⟨u, htu⟩ := hunit
  have hne : (tz != "") = true := bne_iff_ne.mpr htz
  simp [FeatherV1.decodeLocalCell, htu, hne]

/-! ## SQLite laws -/

theorem sqlite_decodeCell_unixSeconds_eq_ok_iff {cell : SqlValue} {instant : Instant} :
    Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant ↔
      ∃ payload : Int64, cell = .integer payload ∧
        (Ticks.ofInt64 .utcInstant .second payload).denote = instant := by
  cases cell with
  | null => simp [Sqlite.decodeCell]
  | integer payload => simp [Sqlite.decodeCell]
  | real _ => simp [Sqlite.decodeCell]
  | text _ => simp [Sqlite.decodeCell]
  | blob _ => simp [Sqlite.decodeCell]

theorem sqlite_decodeCell_unixSeconds_encodeCell {instant : Instant} {cell : SqlValue}
    (h : Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell) :
    Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant := by
  unfold Sqlite.encodeCell at h
  cases ht : instant.toInt64 .second with
  | error e => simp [ht, Except.map, Except.mapError] at h
  | ok payload =>
    simp only [ht, Except.map, Except.mapError, Except.ok.injEq] at h
    subst h
    have hden := Ticks.toInt64_eq_ok_iff.mp ht
    rw [instant_denote] at hden
    exact sqlite_decodeCell_unixSeconds_eq_ok_iff.mpr ⟨payload, rfl, hden.symm⟩

theorem sqlite_encodeCell_unixSeconds_decodeCell {cell : SqlValue} {instant : Instant}
    (h : Sqlite.decodeCell .unixSecondsInt64 cell = .ok instant) :
    Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell := by
  obtain ⟨payload, rfl, hden⟩ := sqlite_decodeCell_unixSeconds_eq_ok_iff.mp h
  have ht : instant.toInt64 .second = .ok payload := by
    apply Ticks.toInt64_eq_ok_iff.mpr
    rw [instant_denote]
    exact hden.symm
  simp [Sqlite.encodeCell, ht, Except.map, Except.mapError]

theorem sqlite_encodeCell_unixSeconds_succeeds_iff (instant : Instant) :
    (∃ cell, Sqlite.encodeCell .unixSecondsInt64 instant = .ok cell) ↔
      instant.ticks % 1000000000 = 0 ∧
        Int64.minValue.toInt ≤ instant.ticks / 1000000000 ∧
        instant.ticks / 1000000000 ≤ Int64.maxValue.toInt := by
  constructor
  · rintro ⟨cell, hcell⟩
    have hdec := sqlite_decodeCell_unixSeconds_encodeCell hcell
    obtain ⟨payload, _, hden⟩ := sqlite_decodeCell_unixSeconds_eq_ok_iff.mp hdec
    have ht : instant.ticks = payload.toInt * 1000000000 := by
      simpa [Ticks.denote, Ticks.ofInt64, TickUnit.nanosecondsPerTick] using
        (congrArg Ticks.ticks hden).symm
    have hmod : instant.ticks % 1000000000 = 0 := by
      rw [ht]; exact Int.mul_emod_left _ _
    have hdiv : instant.ticks / 1000000000 = payload.toInt := by
      rw [ht]; exact Int.mul_ediv_cancel _ (by decide)
    rw [hdiv]
    exact ⟨hmod, Int64.le_toInt payload, Int64.toInt_le payload⟩
  · rintro ⟨hmod, hlo, hhi⟩
    let payload : Int64 := Int64.ofIntLE (instant.ticks / 1000000000) hlo hhi
    have hto : payload.toInt = instant.ticks / 1000000000 := Int64.toInt_ofIntLE
    have hden : (Ticks.ofInt64 .utcInstant .second payload).denote = instant := by
      cases instant with
      | mk ticks =>
        apply congrArg Ticks.mk
        change payload.toInt * 1000000000 = ticks
        rw [hto, Int.mul_comm]
        have := Int.mul_ediv_add_emod ticks 1000000000
        rw [hmod, Int.add_zero] at this
        exact this
    have ht : instant.toInt64 .second = .ok payload := by
      apply Ticks.toInt64_eq_ok_iff.mpr
      rw [instant_denote]
      exact hden.symm
    exact ⟨.integer payload, by simp [Sqlite.encodeCell, ht, Except.map, Except.mapError]⟩

private theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

theorem sqlite_decodeCell_iso8601_utf8 (unit : TickUnit) (s : String) :
    Sqlite.decodeCell (.iso8601Utf8Text unit) (.text (Text.utf8 s)) =
      match Silmaril.Formats.ISO8601.parse s with
      | .error err => .error (.sqliteIso8601 err)
      | .ok dt => .ok dt.utcTicks := by
  unfold Sqlite.decodeCell Text.utf8
  dsimp only
  rw [ite_eq_right (by decide : ¬ (SQLite.Relational.TextEncoding.utf8 ≠ .utf8)), fromUTF8?_toUTF8]
  rfl

theorem sqlite_decodeCell_iso8601_encodeCell {unit : TickUnit} {instant : Instant}
    {cell : SqlValue} (h : Sqlite.encodeCell (.iso8601Utf8Text unit) instant = .ok cell) :
    Sqlite.decodeCell (.iso8601Utf8Text unit) cell = .ok instant := by
  unfold Sqlite.encodeCell at h
  cases hr : instant.rescale unit with
  | none => simp [hr] at h
  | some ticks =>
    simp only [hr] at h
    cases hf : Silmaril.Formats.ISO8601.UTCText.format ticks with
    | error e =>
      cases e
      simp [hf] at h
    | ok text =>
      simp only [hf, Except.ok.injEq] at h
      subst h
      obtain ⟨parsed, hparse, _, hrescale⟩ := Silmaril.Formats.ISO8601.UTCText.parse_format hf
      have hden1 : instant.denote = ticks.denote := Ticks.rescale_eq_some_iff.mp hr
      have hden2 : parsed.utcTicks.denote = ticks.denote := Ticks.rescale_eq_some_iff.mp hrescale
      have heq : parsed.utcTicks = instant := by
        have := hden2.trans hden1.symm
        rw [instant_denote, instant_denote] at this
        exact this
      unfold Sqlite.decodeCell Text.utf8
      dsimp only
      rw [ite_eq_right (by decide : ¬ (SQLite.Relational.TextEncoding.utf8 ≠ .utf8)), fromUTF8?_toUTF8]
      dsimp only
      rw [hparse]
      exact congrArg Except.ok heq

theorem sqlite_encodeCell_iso8601_nanos_succeeds_iff (instant : Instant) :
    (∃ cell, Sqlite.encodeCell (.iso8601Utf8Text .nanosecond) instant = .ok cell) ↔
      let year := (CivilTime.ofTicks instant).date.year
      0 ≤ year ∧ year < 10000 := by
  have hres : instant.rescale .nanosecond = some instant := by
    apply Ticks.rescale_eq_some_iff.mpr
    rfl
  dsimp only [Sqlite.encodeCell]
  rw [hres]
  cases hf : Silmaril.Formats.ISO8601.UTCText.format instant with
  | ok text =>
    simp only [hf, Except.ok.injEq, exists_eq', true_iff]
    by_contra hnot
    have hout : (CivilTime.ofTicks instant).date.year < 0 ∨
        10000 ≤ (CivilTime.ofTicks instant).date.year := by omega
    have herr := (Silmaril.Formats.ISO8601.UTCText.format_eq_error_iff instant
      (CivilTime.ofTicks instant).date.year).mpr ⟨rfl, hout⟩
    rw [hf] at herr
    cases herr
  | error e =>
    cases e with
    | yearOutOfRange year =>
      simp only [hf, reduceCtorEq, exists_false, false_iff]
      obtain ⟨rfl, hout⟩ :=
        (Silmaril.Formats.ISO8601.UTCText.format_eq_error_iff instant year).mp hf
      omega

theorem sqlite_decodeOrderedColumn_length {Row : Type*} {profile : Sqlite.Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : Sqlite.decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    instants.length = rows.length := by
  unfold Sqlite.decodeOrderedColumn Sqlite.requireOrdered at h
  cases hd : decodeColumn (fun r => Sqlite.decodeCell profile (extract r)) rows with
  | error e => simp [hd, Except.mapError] at h
  | ok res =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact decodeColumnAux_length hd

theorem sqlite_decodeOrderedColumn_getElem {Row : Type*} {profile : Sqlite.Profile}
    {extract : Row → SqlValue} {rows : List Row} {instants : List Instant}
    (h : Sqlite.decodeOrderedColumn profile extract (.ordered rows) = .ok instants) :
    ∀ (i : Nat) (hi : i < rows.length),
      Sqlite.decodeCell profile (extract rows[i]) =
        .ok (instants[i]'(by rw [sqlite_decodeOrderedColumn_length h]; exact hi)) := by
  unfold Sqlite.decodeOrderedColumn Sqlite.requireOrdered at h
  cases hd : decodeColumn (fun r => Sqlite.decodeCell profile (extract r)) rows with
  | error e => simp [hd, Except.mapError] at h
  | ok res =>
    simp only [hd, Except.mapError, Except.ok.injEq] at h
    subst h
    exact decodeColumnAux_getElem hd

/-! ## Unified FormatProfile round-trip -/

theorem formatProfile_decodeCell_encodeCell {profile : FormatProfile}
    {instant : Instant} {cell : profile.Cell}
    (h : profile.encodeCell instant = .ok cell) :
    profile.decodeCell cell = .ok instant := by
  cases profile with
  | parquet descriptor => exact parquet_decodeCell_encodeCell h
  | arrow policy metadata => exact arrow_decodeCell_encodeCell h
  | featherV1 policy temporal => exact featherV1_decodeCell_encodeCell h
  | sqlite p =>
    cases p with
    | unixSecondsInt64 => exact sqlite_decodeCell_unixSeconds_encodeCell h
    | iso8601Utf8Text unit => exact sqlite_decodeCell_iso8601_encodeCell h

end Silmaril.Proofs.Formats.TimeSeriesTimestamp
