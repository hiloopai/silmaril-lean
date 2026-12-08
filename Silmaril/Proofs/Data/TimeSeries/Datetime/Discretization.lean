module

public import Silmaril.Data.TimeSeries.Datetime.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Silmaril.Data.TimeSeries.Grid.Thms
import Silmaril.Data.TimeSeries.Thms
import Silmaril.Numeric.Gregorian.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Numeric.UnixRepresentation.Thms
import Silmaril.Proofs.Data.TimeSeries.Datetime.Coordinates
import Silmaril.Proofs.Data.TimeSeries.Datetime.Schedule

public section

namespace Silmaril.Proofs.Data.TimeSeries.Datetime

open scoped NNReal
open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.UnixRepresentation (CivilTime Timespec WordFormat)

variable {kind : Kind} {unit source : TickUnit}

/-! ## Same-unit floor / bin discretization laws (delegated to `toUnitGrid`) -/

theorem binResidual_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ schedule.binResidual t ∧ schedule.binResidual t < schedule.step :=
  ⟨schedule.toUnitGrid.edivOffset_nonneg t.ticks, schedule.toUnitGrid.edivOffset_lt_step t.ticks⟩

theorem floorTick_add_residual (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    (schedule.floorTick t).ticks + schedule.binResidual t = t.ticks :=
  schedule.toUnitGrid.edivTime_add_edivOffset t.ticks

theorem binIndex_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) (k : Int) :
    schedule.binIndex t = k ↔
      (schedule.atIndex k).ticks ≤ t.ticks ∧ t.ticks < (schedule.atIndex (k + 1)).ticks :=
  schedule.toUnitGrid.edivIndex_eq_iff t.ticks k

theorem floorTick_error_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ t.ticks - (schedule.floorTick t).ticks ∧
      t.ticks - (schedule.floorTick t).ticks < schedule.step := by
  have hadd := floorTick_add_residual schedule t
  have hres := binResidual_bounds schedule t
  omega

theorem binIndex_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.binIndex (schedule.atIndex k) = k :=
  schedule.toUnitGrid.edivIndex_atInt k

theorem floorTick_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.floorTick (schedule.atIndex k) = schedule.atIndex k :=
  congrArg Ticks.mk (schedule.toUnitGrid.edivTime_atInt k)

theorem floorTick_idempotent (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick (schedule.floorTick t) = schedule.floorTick t :=
  congrArg Ticks.mk (schedule.toUnitGrid.edivTime_idempotent t.ticks)

theorem floorTick_eq_self_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick t = t ↔ ∃ k : Int, schedule.atIndex k = t := by
  cases t with | mk ticks =>
  simpa only [TickSchedule.floorTick, TickSchedule.atIndex, Ticks.mk.injEq,
    Grid.TickGrid.OnGrid] using
    schedule.toUnitGrid.edivTime_eq_self_iff ticks

theorem binIndex_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    schedule.binIndex t₁ ≤ schedule.binIndex t₂ :=
  schedule.toUnitGrid.edivIndex_mono h

theorem floorTick_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    (schedule.floorTick t₁).ticks ≤ (schedule.floorTick t₂).ticks :=
  schedule.toUnitGrid.edivTime_mono h

theorem binIndex_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.binIndex ⟨t.ticks + m * schedule.step⟩ = schedule.binIndex t + m :=
  schedule.toUnitGrid.edivIndex_add_mul t.ticks m

theorem floorTick_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.floorTick ⟨t.ticks + m * schedule.step⟩ =
      ⟨(schedule.floorTick t).ticks + m * schedule.step⟩ := by
  change schedule.atIndex (schedule.binIndex ⟨t.ticks + m * schedule.step⟩) = _
  rw [binIndex_add_mul_step]
  cases h : schedule.atIndex (schedule.binIndex t + m) with | mk ticks =>
  congr 1
  have hadd := atIndex_add schedule (schedule.binIndex t) m
  rw [h] at hadd
  exact hadd

/-! ## Cross-unit nanosecond-exact floor / bin laws (delegated to `toNanoGrid`) -/

theorem binResidualNanos_bounds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ schedule.binResidualNanos t ∧ schedule.binResidualNanos t < schedule.stepNanos :=
  ⟨schedule.toNanoGrid.edivOffset_nonneg (epochNanos t),
    schedule.toNanoGrid.edivOffset_lt_step (epochNanos t)⟩

theorem epochNanos_floorTickOf_eq_toNanoGrid (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    epochNanos (schedule.floorTickOf t) = schedule.toNanoGrid.edivTime (epochNanos t) :=
  epochNanos_atIndex_eq_toNanoGrid schedule (schedule.binIndexOf t)

theorem floorTickOf_add_residualNanos (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    (schedule.floorTickOf t).denote.ticks + schedule.binResidualNanos t = t.denote.ticks := by
  change epochNanos (schedule.floorTickOf t) + schedule.binResidualNanos t = epochNanos t
  rw [epochNanos_floorTickOf_eq_toNanoGrid]
  exact schedule.toNanoGrid.edivTime_add_edivOffset (epochNanos t)

theorem binIndexOf_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind source) (k : Int) :
    schedule.binIndexOf t = k ↔
      (schedule.atIndex k).denote.ticks ≤ t.denote.ticks ∧
        t.denote.ticks < (schedule.atIndex (k + 1)).denote.ticks := by
  simpa only [TickSchedule.binIndexOf, epochNanos, ← epochNanos_atIndex_eq_toNanoGrid] using
    schedule.toNanoGrid.edivIndex_eq_iff (epochNanos t) k

theorem binIndexOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.binIndexOf t = schedule.binIndex t := by
  apply (binIndexOf_eq_iff schedule t (schedule.binIndex t)).mpr
  have hbin := (binIndex_eq_iff schedule t (schedule.binIndex t)).mp rfl
  exact ⟨(epochNanos_le_iff _ _).mpr hbin.1, (epochNanos_lt_iff _ _).mpr hbin.2⟩

theorem floorTickOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTickOf t = schedule.floorTick t := by
  simp only [TickSchedule.floorTickOf, TickSchedule.floorTick, TickSchedule.atIndex,
    Grid.PosTickGrid.edivTime, binIndexOf_sameUnit]
  rfl

theorem floorTickOf_error_nanos (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ t.denote.ticks - (schedule.floorTickOf t).denote.ticks ∧
      t.denote.ticks - (schedule.floorTickOf t).denote.ticks < schedule.stepNanos := by
  have hadd := floorTickOf_add_residualNanos schedule t
  have hres := binResidualNanos_bounds schedule t
  omega

theorem floorTickOf_error_seconds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ epochSeconds t - epochSeconds (schedule.floorTickOf t) ∧
      epochSeconds t - epochSeconds (schedule.floorTickOf t) < schedule.stepSeconds := by
  have herr := floorTickOf_error_nanos schedule t
  rw [epochSeconds_sub]
  simp only [nanoDiff, TickSchedule.stepSeconds]
  have hlo : (0 : ℝ) ≤ ((t.denote.ticks - (schedule.floorTickOf t).denote.ticks : Int) : ℝ) := by
    exact_mod_cast herr.1
  have hhi : ((t.denote.ticks - (schedule.floorTickOf t).denote.ticks : Int) : ℝ) <
      (schedule.stepNanos : ℝ) := Int.cast_lt.mpr herr.2
  constructor <;> linarith

theorem nndist_floorTickOf_le (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    nndist (epochSeconds t) (epochSeconds (schedule.floorTickOf t)) ≤ schedule.stepBudget := by
  change dist (epochSeconds t) (epochSeconds (schedule.floorTickOf t)) ≤ schedule.stepSeconds
  have herr := floorTickOf_error_seconds schedule t
  rw [Real.dist_eq, abs_of_nonneg herr.1]
  exact herr.2.le

theorem floorTickOf_denote_eq_self_iff (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    (schedule.floorTickOf t).denote = t.denote ↔ ∃ k : Int, (schedule.atIndex k).denote = t.denote := by
  have hgrid := schedule.toNanoGrid.edivTime_eq_self_iff (epochNanos t)
  rw [← epochNanos_floorTickOf_eq_toNanoGrid] at hgrid
  constructor
  · intro h
    exact ⟨schedule.binIndexOf t, h⟩
  · rintro ⟨k, hk⟩
    have hidx : schedule.binIndexOf t = k := by
      apply (binIndexOf_eq_iff schedule t k).mpr
      rw [← hk]
      refine ⟨le_refl _, ?_⟩
      exact (epochNanos_lt_iff _ _).mpr ((atIndex_lt_iff schedule k (k + 1)).mpr (by omega))
    simp only [TickSchedule.floorTickOf, hidx, hk]

theorem binIndexOf_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : t₁.denote.ticks ≤ t₂.denote.ticks) :
    schedule.binIndexOf t₁ ≤ schedule.binIndexOf t₂ :=
  schedule.toNanoGrid.edivIndex_mono h

theorem binIndexOf_lt_of_step_le (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : schedule.stepNanos ≤ t₂.denote.ticks - t₁.denote.ticks) :
    schedule.binIndexOf t₁ < schedule.binIndexOf t₂ := by
  have h1 := (binIndexOf_eq_iff schedule t₁ (schedule.binIndexOf t₁)).mp rfl
  have h2 := (binIndexOf_eq_iff schedule t₂ (schedule.binIndexOf t₂)).mp rfl
  have hnext : (schedule.atIndex (schedule.binIndexOf t₁ + 1)).denote.ticks =
      (schedule.atIndex (schedule.binIndexOf t₁)).denote.ticks + schedule.stepNanos := by
    rw [atIndex_denote, atIndex_denote, atIndex_add, Int.one_mul]
    rfl
  have hle : (schedule.atIndex (schedule.binIndexOf t₁ + 1)).denote.ticks ≤ t₂.denote.ticks := by
    omega
  have hlt : (schedule.atIndex (schedule.binIndexOf t₁ + 1)).denote.ticks <
      (schedule.atIndex (schedule.binIndexOf t₂ + 1)).denote.ticks :=
    lt_of_le_of_lt hle h2.2
  have hk := (atIndex_lt_iff schedule _ _).mp ((epochNanos_lt_iff _ _).mp hlt)
  omega

/-! ## Real-time coordinate (`toSecondsGrid`) scaling agreement with `toNanoGrid` -/

theorem toSecondsGrid_floorIndex_epochSeconds (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    schedule.toSecondsGrid.floorIndex (epochSeconds t) = schedule.binIndexOf t := by
  rw [TickSchedule.binIndexOf, ← schedule.toNanoGrid.toReal_floorIndex (epochNanos t)]
  simp only [Grid.PosTickGrid.floorIndex, TickSchedule.toSecondsGrid, TickSchedule.toNanoGrid,
    Grid.PosTickGrid.toReal, epochSeconds, TickSchedule.stepSeconds, epochNanos]
  congr 1
  field_simp

theorem toSecondsGrid_floorTime_epochSeconds (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    schedule.toSecondsGrid.floorTime (epochSeconds t) = epochSeconds (schedule.floorTickOf t) := by
  rw [Grid.PosTickGrid.floorTime, toSecondsGrid_floorIndex_epochSeconds, toSecondsGrid_atInt]
  rfl

theorem toSecondsGrid_floorOffset_epochSeconds (schedule : TickSchedule kind unit)
    (t : Ticks kind source) :
    schedule.toSecondsGrid.floorOffset (epochSeconds t) =
      (schedule.binResidualNanos t : ℝ) / 1000000000 := by
  rw [Grid.PosTickGrid.floorOffset, toSecondsGrid_floorTime_epochSeconds, epochSeconds_sub]
  have hres : nanoDiff (schedule.floorTickOf t) t = schedule.binResidualNanos t := by
    have hadd := floorTickOf_add_residualNanos schedule t
    simp only [nanoDiff]
    omega
  rw [hres]

/-! ## Connections to `UnixRepresentation.quantize` and `Gregorian.CivilDate` -/

theorem epochUnit_floorTickOf_eq_quantize_floor (kind : Kind) (source target : TickUnit)
    (t : Ticks kind source) :
    some ((TickSchedule.epochUnit kind target).floorTickOf t) =
      Silmaril.Numeric.UnixRepresentation.quantize t target .floor := by
  simp only [TickSchedule.floorTickOf, TickSchedule.atIndex, TickSchedule.binIndexOf,
    TickSchedule.epochUnit, TickSchedule.toUnitGrid, TickSchedule.toNanoGrid,
    TickSchedule.stepNanos, Grid.PosTickGrid.edivIndex, Grid.TickGrid.atInt_int,
    epochNanos, Ticks.denote, Silmaril.Numeric.UnixRepresentation.quantize,
    Int.zero_mul, Int.sub_zero, Int.one_mul, Int.zero_add, Int.mul_one]
  rfl

theorem uniformDays_binIndexOf_civilDate (kind : Kind) (unit : TickUnit) (t : Ticks kind unit) :
    CivilDate.ofEpochDay ((TickSchedule.uniformDays kind).binIndexOf t) =
      (CivilTime.ofTicks t).date := by
  simp only [TickSchedule.uniformDays, TickSchedule.binIndexOf, TickSchedule.toNanoGrid,
    TickSchedule.stepNanos, Grid.PosTickGrid.edivIndex, epochNanos, Ticks.denote,
    TickUnit.nanosecondsPerTick, CivilTime.ofTicks, CivilTime.ofTimespec, Timespec.ofTicks,
    Int.zero_mul, Int.sub_zero]
  congr 1
  have h : (86400 : Int) * 1000000000 = 1000000000 * 86400 := by decide
  rw [h]
  exact (Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 1000000000)).symm

theorem uniformDays_atIndex_civilTime (kind : Kind) (day : Int) :
    CivilTime.ofTicks ((TickSchedule.uniformDays kind).atIndex day) =
      ⟨CivilDate.ofEpochDay day, 0, 0, 0, ⟨0, by decide⟩⟩ := by
  have hat : (TickSchedule.uniformDays kind).atIndex day = ⟨day * 86400⟩ := by
    apply (epochNanos_eq_iff _ _).mp
    simp only [epochNanos, Ticks.denote]
    rw [atIndex_ticks_eq]
    simp [TickSchedule.uniformDays]
  rw [hat]
  simp only [CivilTime.ofTicks, CivilTime.ofTimespec, Timespec.ofTicks, Ticks.denote,
    TickUnit.nanosecondsPerTick]
  have h1 : day * 86400 * 1000000000 / 1000000000 = day * 86400 :=
    Int.mul_ediv_cancel (day * 86400) (by decide)
  have h2 : day * 86400 * 1000000000 % 1000000000 = 0 :=
    Int.mul_emod_left (day * 86400) 1000000000
  have h3 : day * 86400 / 86400 = day := Int.mul_ediv_cancel day (by decide)
  have h4 : day * 86400 % 86400 = 0 := Int.mul_emod_left day 86400
  simp only [h1, h2, h3, h4]
  rfl

/-! ## Series-level discretization, Grid bridges, overflow, and candidate bridges -/

variable {n : Nat} {Value Ideal : Type*}

private theorem series_ext' {Time Value : Type*} {s₁ s₂ : Series n Time Value}
    (ht : s₁.timestamps = s₂.timestamps) (hv : s₁.values = s₂.values) : s₁ = s₂ := by
  change Series.ofColumns s₁.timestamps s₁.values = Series.ofColumns s₂.timestamps s₂.values
  rw [ht, hv]

theorem mapTime_ticks_discretize_sameUnit (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind unit) Value) :
    (schedule.discretize s).mapTime Ticks.ticks =
      schedule.toUnitGrid.discretizeIntTime (s.mapTime Ticks.ticks) := by
  refine series_ext' (funext fun i => ?_) rfl
  change (schedule.floorTickOf (s.timestamps i)).ticks =
    schedule.toUnitGrid.edivTime (s.timestamps i).ticks
  rw [floorTickOf_sameUnit]
  rfl

theorem toEpochNanos_discretize (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) :
    toEpochNanos (schedule.discretize s) =
      schedule.toNanoGrid.discretizeIntTime (toEpochNanos s) := by
  refine series_ext' (funext fun i => ?_) rfl
  exact epochNanos_floorTickOf_eq_toNanoGrid schedule (s.timestamps i)

theorem toSecondsGrid_discretizeRealIndex_toEpochSeconds (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) :
    schedule.toSecondsGrid.discretizeRealIndex (toEpochSeconds s) =
      schedule.discretizeBins s := by
  refine series_ext' (funext fun i => ?_) rfl
  exact toSecondsGrid_floorIndex_epochSeconds schedule (s.timestamps i)

theorem toSecondsGrid_discretizeRealTime_toEpochSeconds (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) :
    schedule.toSecondsGrid.discretizeRealTime (toEpochSeconds s) =
      toEpochSeconds (schedule.discretize s) := by
  refine series_ext' (funext fun i => ?_) rfl
  exact toSecondsGrid_floorTime_epochSeconds schedule (s.timestamps i)

theorem discretize_ofSchedule (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    schedule.discretize (schedule.ofSchedule values) = schedule.ofSchedule values := by
  refine series_ext' (funext fun i => ?_) rfl
  change schedule.floorTickOf (schedule.times n i) = schedule.times n i
  rw [times_eq_atIndex, floorTickOf_sameUnit, floorTick_atIndex]

theorem discretize_ofSparseSchedule (schedule : TickSchedule kind unit) (indices : Fin n → Int)
    (values : Fin n → Value) :
    schedule.discretize (schedule.ofSparseSchedule indices values) =
      schedule.ofSparseSchedule indices values := by
  refine series_ext' (funext fun i => ?_) rfl
  change schedule.floorTickOf (schedule.atIndex (indices i)) = schedule.atIndex (indices i)
  rw [floorTickOf_sameUnit, floorTick_atIndex]

theorem discretize_mono (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value}
    (h : Monotone (fun i => (s.timestamps i).ticks)) :
    Monotone (fun i => ((schedule.discretize s).timestamps i).ticks) := by
  intro i j hij
  change (schedule.floorTickOf (s.timestamps i)).ticks ≤
    (schedule.floorTickOf (s.timestamps j)).ticks
  exact (atIndex_le_iff schedule _ _).mpr
    (binIndexOf_mono schedule ((epochNanos_le_iff _ _).mpr (h hij)))

theorem discretize_strictMono_of_gaps (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value}
    (h : ∀ i : Fin (n - 1),
      schedule.stepNanos ≤
        nanoDiff (s.timestamps (Operations.segmentLeft i))
          (s.timestamps (Operations.segmentRight i))) :
    StrictMono (fun i => ((schedule.discretize s).timestamps i).ticks) := by
  rw [Grid.strictMono_iff_adjacent]
  intro i
  have hg := h i
  simp only [nanoDiff] at hg
  exact (atIndex_lt_iff schedule _ _).mpr (binIndexOf_lt_of_step_le schedule hg)

theorem discretizeExact?_eq_some_iff (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind unit) Value} :
    schedule.discretizeExact? s = some s' ↔
      (∀ i, ∃ k : Int, (schedule.atIndex k).denote = (s.timestamps i).denote) ∧
        s' = schedule.discretize s := by
  unfold TickSchedule.discretizeExact?
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨indices, htrav, rfl⟩
    have hidx : ∀ i, (schedule.atIndex (indices i)).denote = (s.timestamps i).denote := fun i =>
      (exactIndexOf?_eq_some_iff schedule (s.timestamps i) (indices i)).mp
        (traverseFinOption_eq_some_iff.mp htrav i)
    refine ⟨fun i => ⟨indices i, hidx i⟩, ?_⟩
    refine series_ext' (funext fun i => ?_) rfl
    change schedule.atIndex (indices i) = schedule.floorTickOf (s.timestamps i)
    have hbin : schedule.binIndexOf (s.timestamps i) = indices i := by
      apply (binIndexOf_eq_iff schedule _ _).mpr
      rw [← hidx i]
      exact ⟨le_refl _, (epochNanos_lt_iff _ _).mpr ((atIndex_lt_iff schedule _ _).mpr (by omega))⟩
    simp only [TickSchedule.floorTickOf, hbin]
  · rintro ⟨hsparse, rfl⟩
    refine ⟨fun i => schedule.binIndexOf (s.timestamps i), ?_, series_ext' rfl rfl⟩
    apply traverseFinOption_eq_some_iff.mpr
    intro i
    exact (exactIndexOf?_eq_some_iff schedule _ _).mpr
      ((floorTickOf_denote_eq_self_iff schedule _).mpr (hsparse i))

theorem discretizeWord_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    {s : Series n (Ticks kind source) Value} {s' : Series n format.Payload Value} :
    schedule.discretizeWord format s = .ok s' ↔
      s'.values = s.values ∧
        ∀ i, format.decode kind unit (s'.timestamps i) = schedule.floorTickOf (s.timestamps i) := by
  unfold TickSchedule.discretizeWord
  rw [toWordTimestamps_exact_eq_ok_iff]
  constructor
  · rintro ⟨hvals, hden⟩
    refine ⟨hvals, fun i => ?_⟩
    exact ((epochNanos_eq_iff _ _).mp (congrArg Ticks.ticks (hden i))).symm
  · rintro ⟨hvals, hdec⟩
    refine ⟨hvals, fun i => ?_⟩
    change (schedule.floorTickOf (s.timestamps i)).denote =
      (format.decode kind unit (s'.timestamps i)).denote
    rw [hdec i]

theorem discretizeWord_exists_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (s : Series n (Ticks kind source) Value) :
    (∃ s', schedule.discretizeWord format s = .ok s') ↔
      ∀ i, format.InRange (schedule.floorTickOf (s.timestamps i)).ticks := by
  constructor
  · rintro ⟨s', hs'⟩ i
    have hdec := (discretizeWord_eq_ok_iff schedule format).mp hs' |>.2 i
    rw [← hdec]
    exact WordFormat.toInt_inRange (s'.timestamps i)
  · intro h
    refine ⟨Series.ofColumns (fun i => format.ofInt (schedule.floorTickOf (s.timestamps i)).ticks (h i))
      s.values, ?_⟩
    apply (discretizeWord_eq_ok_iff schedule format).mpr
    refine ⟨rfl, fun i => ?_⟩
    change format.decode kind unit (format.ofInt (schedule.floorTickOf (s.timestamps i)).ticks (h i)) = _
    simp only [WordFormat.decode, WordFormat.toInt_ofInt (h i)]

theorem discretize_mem_candidates [PseudoMetricSpace Ideal]
    (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value)
    (decodeValue : Value → Ideal) {f : ℝ → Ideal}
    {validTimes : (Fin n → ℝ) → Prop}
    (hvalid : validTimes (fun i => epochSeconds (s.timestamps i)))
    {eligible : Series n (Ticks kind unit) Value → (ℝ → Ideal) → Prop}
    (heligible : eligible (schedule.discretize s) f)
    {valueBudget : ℝ≥0}
    (hv : ∀ i, nndist (f (epochSeconds (s.timestamps i))) (decodeValue (s.values i)) ≤ valueBudget) :
    f ∈ candidates (errorModel decodeValue) (schedule.discretize s) validTimes
      ⟨schedule.stepBudget, valueBudget⟩ eligible := by
  refine ⟨heligible, fun i => epochSeconds (s.timestamps i), hvalid,
    (ErrorModel.seriesError_within_iff _ _ _ _ _).2 ?_⟩
  intro i
  exact ⟨nndist_floorTickOf_le schedule (s.timestamps i), hv i⟩

theorem discretize_recorded_value_error_le [PseudoMetricSpace Ideal]
    (schedule : TickSchedule kind unit) (s : Series n (Ticks kind source) Value)
    (decodeValue : Value → Ideal) {f : ℝ → Ideal} {K : ℝ≥0} (hf : LipschitzWith K f)
    {validTimes : (Fin n → ℝ) → Prop}
    (hvalid : validTimes (fun i => epochSeconds (s.timestamps i)))
    {eligible : Series n (Ticks kind unit) Value → (ℝ → Ideal) → Prop}
    (heligible : eligible (schedule.discretize s) f)
    {valueBudget : ℝ≥0}
    (hv : ∀ i, nndist (f (epochSeconds (s.timestamps i))) (decodeValue (s.values i)) ≤ valueBudget)
    (i : Fin n) :
    nndist (f (epochSeconds ((schedule.discretize s).timestamps i))) (decodeValue (s.values i)) ≤
      valueBudget + K * schedule.stepBudget :=
  recorded_value_error_le hf
    (discretize_mem_candidates schedule s decodeValue hvalid heligible hv) i

end Silmaril.Proofs.Data.TimeSeries.Datetime
