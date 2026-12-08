module

public import Silmaril.Data.TimeSeries.Datetime.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

/-! ## Same-unit floor / bin discretization laws -/

theorem binResidual_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ schedule.binResidual t ∧ schedule.binResidual t < schedule.step :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt schedule.step_pos),
    Int.emod_lt_of_pos _ schedule.step_pos⟩

theorem floorTick_add_residual (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    (schedule.floorTick t).ticks + schedule.binResidual t = t.ticks := by
  simp only [TickSchedule.floorTick, TickSchedule.atIndex, TickSchedule.binIndex,
    TickSchedule.binResidual]
  have h := Int.ediv_mul_add_emod (t.ticks - schedule.origin.ticks) schedule.step
  omega

theorem inBin_binIndex (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.InBin (schedule.binIndex t) t := by
  have hadd := floorTick_add_residual schedule t
  have hres := binResidual_bounds schedule t
  unfold TickSchedule.InBin
  simp only [TickSchedule.floorTick] at hadd
  have hnext : (schedule.atIndex (schedule.binIndex t + 1)).ticks =
      (schedule.atIndex (schedule.binIndex t)).ticks + schedule.step := by
    rw [atIndex_add, Int.one_mul]
  omega

theorem binIndex_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) (k : Int) :
    schedule.binIndex t = k ↔ schedule.InBin k t := by
  constructor
  · rintro rfl
    exact inBin_binIndex schedule t
  · rintro ⟨hlo, hhi⟩
    have hbin := inBin_binIndex schedule t
    have hlt₁ : (schedule.atIndex (schedule.binIndex t)).ticks < (schedule.atIndex (k + 1)).ticks :=
      lt_of_le_of_lt hbin.1 hhi
    have hlt₂ : (schedule.atIndex k).ticks < (schedule.atIndex (schedule.binIndex t + 1)).ticks :=
      lt_of_le_of_lt hlo hbin.2
    have h1 := (atIndex_lt_iff schedule _ _).mp hlt₁
    have h2 := (atIndex_lt_iff schedule _ _).mp hlt₂
    omega

theorem floorTick_error_bounds (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    0 ≤ t.ticks - (schedule.floorTick t).ticks ∧
      t.ticks - (schedule.floorTick t).ticks < schedule.step := by
  have hadd := floorTick_add_residual schedule t
  have hres := binResidual_bounds schedule t
  omega

theorem binIndex_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.binIndex (schedule.atIndex k) = k := by
  apply (binIndex_eq_iff schedule (schedule.atIndex k) k).mpr
  refine ⟨le_refl _, ?_⟩
  exact (atIndex_lt_iff schedule k (k + 1)).mpr (by omega)

theorem floorTick_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    schedule.floorTick (schedule.atIndex k) = schedule.atIndex k := by
  simp only [TickSchedule.floorTick, binIndex_atIndex]

theorem floorTick_onGrid (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.OnGrid (schedule.floorTick t) :=
  (onGrid_iff_exists schedule _).mpr ⟨schedule.binIndex t, rfl⟩

theorem floorTick_idempotent (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick (schedule.floorTick t) = schedule.floorTick t :=
  floorTick_atIndex schedule (schedule.binIndex t)

theorem floorTick_eq_self_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTick t = t ↔ schedule.OnGrid t := by
  constructor
  · intro h
    rw [← h]
    exact floorTick_onGrid schedule t
  · intro h
    rcases (onGrid_iff_exists schedule t).mp h with ⟨k, rfl⟩
    exact floorTick_atIndex schedule k

theorem binIndex_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    schedule.binIndex t₁ ≤ schedule.binIndex t₂ := by
  have h1 := inBin_binIndex schedule t₁
  have h2 := inBin_binIndex schedule t₂
  have hlt : (schedule.atIndex (schedule.binIndex t₁)).ticks <
      (schedule.atIndex (schedule.binIndex t₂ + 1)).ticks :=
    lt_of_le_of_lt (le_trans h1.1 h) h2.2
  have hk := (atIndex_lt_iff schedule _ _).mp hlt
  omega

theorem floorTick_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind unit}
    (h : t₁.ticks ≤ t₂.ticks) :
    (schedule.floorTick t₁).ticks ≤ (schedule.floorTick t₂).ticks :=
  (atIndex_le_iff schedule _ _).mpr (binIndex_mono schedule h)

theorem binIndex_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.binIndex ⟨t.ticks + m * schedule.step⟩ = schedule.binIndex t + m := by
  apply (binIndex_eq_iff schedule _ _).mpr
  have hbin := inBin_binIndex schedule t
  unfold TickSchedule.InBin at hbin ⊢
  rw [atIndex_add, show schedule.binIndex t + m + 1 = (schedule.binIndex t + 1) + m by omega,
    atIndex_add]
  dsimp only
  omega

theorem floorTick_add_mul_step (schedule : TickSchedule kind unit) (t : Ticks kind unit) (m : Int) :
    schedule.floorTick ⟨t.ticks + m * schedule.step⟩ =
      ⟨(schedule.floorTick t).ticks + m * schedule.step⟩ := by
  simp only [TickSchedule.floorTick, binIndex_add_mul_step]
  cases h : schedule.atIndex (schedule.binIndex t + m) with | mk ticks =>
  congr 1
  have hadd := atIndex_add schedule (schedule.binIndex t) m
  rw [h] at hadd
  exact hadd

/-! ## Cross-unit nanosecond-exact floor / bin laws -/

theorem binResidualNanos_bounds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    0 ≤ schedule.binResidualNanos t ∧ schedule.binResidualNanos t < schedule.stepNanos :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt schedule.stepNanos_pos),
    Int.emod_lt_of_pos _ schedule.stepNanos_pos⟩

theorem floorTickOf_add_residualNanos (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    (schedule.floorTickOf t).denote.ticks + schedule.binResidualNanos t = t.denote.ticks := by
  rw [TickSchedule.floorTickOf, atIndex_denote]
  simp only [TickSchedule.denote, TickSchedule.atIndex, TickSchedule.binIndexOf,
    TickSchedule.binResidualNanos]
  have h := Int.ediv_mul_add_emod (t.denote.ticks - schedule.origin.denote.ticks) schedule.stepNanos
  omega

theorem inBinNanos_binIndexOf (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    schedule.InBinNanos (schedule.binIndexOf t) t := by
  have hadd := floorTickOf_add_residualNanos schedule t
  have hres := binResidualNanos_bounds schedule t
  unfold TickSchedule.InBinNanos
  simp only [TickSchedule.floorTickOf] at hadd
  have hnext : (schedule.atIndex (schedule.binIndexOf t + 1)).denote.ticks =
      (schedule.atIndex (schedule.binIndexOf t)).denote.ticks + schedule.stepNanos := by
    rw [atIndex_denote, atIndex_denote, atIndex_add, Int.one_mul]
    rfl
  omega

theorem binIndexOf_eq_iff (schedule : TickSchedule kind unit) (t : Ticks kind source) (k : Int) :
    schedule.binIndexOf t = k ↔ schedule.InBinNanos k t := by
  constructor
  · rintro rfl
    exact inBinNanos_binIndexOf schedule t
  · rintro ⟨hlo, hhi⟩
    have hbin := inBinNanos_binIndexOf schedule t
    have hlt₁ : (schedule.atIndex (schedule.binIndexOf t)).denote.ticks <
        (schedule.atIndex (k + 1)).denote.ticks :=
      lt_of_le_of_lt hbin.1 hhi
    have hlt₂ : (schedule.atIndex k).denote.ticks <
        (schedule.atIndex (schedule.binIndexOf t + 1)).denote.ticks :=
      lt_of_le_of_lt hlo hbin.2
    have h1 := (atIndex_lt_iff schedule _ _).mp ((epochNanos_lt_iff _ _).mp hlt₁)
    have h2 := (atIndex_lt_iff schedule _ _).mp ((epochNanos_lt_iff _ _).mp hlt₂)
    omega

theorem binIndexOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.binIndexOf t = schedule.binIndex t := by
  apply (binIndexOf_eq_iff schedule t (schedule.binIndex t)).mpr
  have hbin := inBin_binIndex schedule t
  exact ⟨(epochNanos_le_iff _ _).mpr hbin.1, (epochNanos_lt_iff _ _).mpr hbin.2⟩

theorem floorTickOf_sameUnit (schedule : TickSchedule kind unit) (t : Ticks kind unit) :
    schedule.floorTickOf t = schedule.floorTick t := by
  simp only [TickSchedule.floorTickOf, TickSchedule.floorTick, binIndexOf_sameUnit]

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
    (schedule.floorTickOf t).denote = t.denote ↔ schedule.OnGridNanos t := by
  constructor
  · intro h
    exact (onGridNanos_iff_exists schedule t).mpr ⟨schedule.binIndexOf t, h⟩
  · intro h
    rcases (onGridNanos_iff_exists schedule t).mp h with ⟨k, hk⟩
    have hidx : schedule.binIndexOf t = k := by
      apply (binIndexOf_eq_iff schedule t k).mpr
      unfold TickSchedule.InBinNanos
      rw [← hk]
      refine ⟨le_refl _, ?_⟩
      exact (epochNanos_lt_iff _ _).mpr ((atIndex_lt_iff schedule k (k + 1)).mpr (by omega))
    simp only [TickSchedule.floorTickOf, hidx, hk]

theorem binIndexOf_mono (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : t₁.denote.ticks ≤ t₂.denote.ticks) :
    schedule.binIndexOf t₁ ≤ schedule.binIndexOf t₂ := by
  have h1 := inBinNanos_binIndexOf schedule t₁
  have h2 := inBinNanos_binIndexOf schedule t₂
  have hlt : (schedule.atIndex (schedule.binIndexOf t₁)).denote.ticks <
      (schedule.atIndex (schedule.binIndexOf t₂ + 1)).denote.ticks :=
    lt_of_le_of_lt (le_trans h1.1 h) h2.2
  have hk := (atIndex_lt_iff schedule _ _).mp ((epochNanos_lt_iff _ _).mp hlt)
  omega

theorem binIndexOf_lt_of_step_le (schedule : TickSchedule kind unit) {t₁ t₂ : Ticks kind source}
    (h : schedule.stepNanos ≤ t₂.denote.ticks - t₁.denote.ticks) :
    schedule.binIndexOf t₁ < schedule.binIndexOf t₂ := by
  have h1 := inBinNanos_binIndexOf schedule t₁
  have h2 := inBinNanos_binIndexOf schedule t₂
  unfold TickSchedule.InBinNanos at h1 h2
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

/-! ## Real-time floor discretization and agreement -/

theorem floorRealIndex_epochSeconds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    schedule.floorRealIndex (epochSeconds t) = schedule.binIndexOf t := by
  unfold TickSchedule.floorRealIndex
  rw [Int.floor_eq_iff]
  have hbin := inBinNanos_binIndexOf schedule t
  have hstep : (0 : ℝ) < schedule.stepSeconds := schedule.stepSeconds_pos
  have hsec_lo : epochSeconds (schedule.atIndex (schedule.binIndexOf t)) ≤ epochSeconds t := by
    simp only [epochSeconds]
    have h : ((schedule.atIndex (schedule.binIndexOf t)).denote.ticks : ℝ) ≤ (t.denote.ticks : ℝ) :=
      Int.cast_le.mpr hbin.1
    linarith
  have hsec_hi : epochSeconds t < epochSeconds (schedule.atIndex (schedule.binIndexOf t + 1)) := by
    simp only [epochSeconds]
    have h : (t.denote.ticks : ℝ) <
        ((schedule.atIndex (schedule.binIndexOf t + 1)).denote.ticks : ℝ) :=
      Int.cast_lt.mpr hbin.2
    linarith
  rw [epochSeconds_atIndex] at hsec_lo hsec_hi
  push_cast at hsec_hi
  constructor
  · rw [le_div_iff₀ hstep]
    linarith
  · rw [div_lt_iff₀ hstep]
    linarith

theorem floorRealTick_epochSeconds (schedule : TickSchedule kind unit) (t : Ticks kind source) :
    schedule.floorRealTick (epochSeconds t) = schedule.floorTickOf t := by
  simp only [TickSchedule.floorRealTick, TickSchedule.floorTickOf, floorRealIndex_epochSeconds]

theorem floorRealTick_error_seconds (schedule : TickSchedule kind unit) (t : ℝ) :
    0 ≤ t - epochSeconds (schedule.floorRealTick t) ∧
      t - epochSeconds (schedule.floorRealTick t) < schedule.stepSeconds := by
  unfold TickSchedule.floorRealTick TickSchedule.floorRealIndex
  rw [epochSeconds_atIndex]
  have hstep : (0 : ℝ) < schedule.stepSeconds := schedule.stepSeconds_pos
  have hlo : (⌊(t - epochSeconds schedule.origin) / schedule.stepSeconds⌋ : ℝ) ≤
      (t - epochSeconds schedule.origin) / schedule.stepSeconds := Int.floor_le _
  have hhi : (t - epochSeconds schedule.origin) / schedule.stepSeconds <
      (⌊(t - epochSeconds schedule.origin) / schedule.stepSeconds⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (⌊(t - epochSeconds schedule.origin) / schedule.stepSeconds⌋ : ℝ) *
      schedule.stepSeconds ≤ t - epochSeconds schedule.origin :=
    (le_div_iff₀ hstep).mp hlo
  have h2 : t - epochSeconds schedule.origin <
      ((⌊(t - epochSeconds schedule.origin) / schedule.stepSeconds⌋ : ℝ) + 1) *
        schedule.stepSeconds :=
    (div_lt_iff₀ hstep).mp hhi
  constructor <;> linarith

/-! ## Connections to `UnixRepresentation.quantize` and `Gregorian.CivilDate` -/

theorem epochUnit_floorTickOf_eq_quantize_floor (kind : Kind) (source target : TickUnit)
    (t : Ticks kind source) :
    some ((TickSchedule.epochUnit kind target).floorTickOf t) =
      Silmaril.Numeric.UnixRepresentation.quantize t target .floor := by
  simp only [TickSchedule.epochUnit, TickSchedule.floorTickOf, TickSchedule.atIndex,
    TickSchedule.binIndexOf, TickSchedule.stepNanos, Ticks.denote,
    Silmaril.Numeric.UnixRepresentation.quantize, Int.zero_mul, Int.sub_zero,
    Int.one_mul, Int.zero_add, Int.mul_one]

theorem uniformDays_binIndexOf_civilDate (kind : Kind) (unit : TickUnit) (t : Ticks kind unit) :
    CivilDate.ofEpochDay ((TickSchedule.uniformDays kind).binIndexOf t) =
      (CivilTime.ofTicks t).date := by
  simp only [TickSchedule.uniformDays, TickSchedule.binIndexOf, TickSchedule.stepNanos,
    Ticks.denote, TickUnit.nanosecondsPerTick, CivilTime.ofTicks, CivilTime.ofTimespec,
    Timespec.ofTicks, Int.zero_mul, Int.sub_zero]
  congr 1
  have h : (86400 : Int) * 1000000000 = 1000000000 * 86400 := by decide
  rw [h, ← Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 1000000000)]

theorem uniformDays_atIndex_civilTime (kind : Kind) (day : Int) :
    CivilTime.ofTicks ((TickSchedule.uniformDays kind).atIndex day) =
      ⟨CivilDate.ofEpochDay day, 0, 0, 0, ⟨0, by decide⟩⟩ := by
  simp only [TickSchedule.uniformDays, TickSchedule.atIndex, CivilTime.ofTicks,
    CivilTime.ofTimespec, Timespec.ofTicks, Ticks.denote, TickUnit.nanosecondsPerTick,
    Int.zero_add]
  have h1 : day * 86400 * 1000000000 / 1000000000 = day * 86400 :=
    Int.mul_ediv_cancel (day * 86400) (by decide)
  have h2 : day * 86400 * 1000000000 % 1000000000 = 0 :=
    Int.mul_emod_left (day * 86400) 1000000000
  have h3 : day * 86400 / 86400 = day := Int.mul_ediv_cancel day (by decide)
  have h4 : day * 86400 % 86400 = 0 := Int.mul_emod_left day 86400
  simp only [h1, h2, h3, h4]
  rfl

/-! ## Series-level discretization, monotonicity, overflow, and candidate bridges -/

variable {n : Nat} {Value Ideal : Type*}

private theorem series_ext' {Time Value : Type*} {s₁ s₂ : Series n Time Value}
    (ht : s₁.timestamps = s₂.timestamps) (hv : s₁.values = s₂.values) : s₁ = s₂ := by
  change Series.ofColumns s₁.timestamps s₁.values = Series.ofColumns s₂.timestamps s₂.values
  rw [ht, hv]

theorem discretize_isSparseOn (schedule : TickSchedule kind unit)
    (s : Series n (Ticks kind source) Value) :
    schedule.IsSparseOn (schedule.discretize s) := by
  intro i
  exact (onGrid_iff_exists schedule _).mpr ⟨schedule.binIndexOf (s.timestamps i), rfl⟩

theorem discretize_ofSchedule (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    schedule.discretize (schedule.ofSchedule values) = schedule.ofSchedule values := by
  refine series_ext' (funext fun i => ?_) rfl
  change schedule.floorTickOf (schedule.atIndex i.val) = schedule.atIndex i.val
  rw [floorTickOf_sameUnit, floorTick_atIndex]

theorem discretize_ofSparseSchedule (schedule : TickSchedule kind unit) (indices : Fin n → Int)
    (values : Fin n → Value) :
    schedule.discretize (schedule.ofSparseSchedule indices values) =
      schedule.ofSparseSchedule indices values := by
  refine series_ext' (funext fun i => ?_) rfl
  change schedule.floorTickOf (schedule.atIndex (indices i)) = schedule.atIndex (indices i)
  rw [floorTickOf_sameUnit, floorTick_atIndex]

theorem discretize_nondecreasing (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value} (h : Nondecreasing s.timestamps) :
    Nondecreasing (schedule.discretize s).timestamps := by
  intro i j hij
  change (schedule.floorTickOf (s.timestamps i)).ticks ≤
    (schedule.floorTickOf (s.timestamps j)).ticks
  exact (atIndex_le_iff schedule _ _).mpr
    (binIndexOf_mono schedule ((epochNanos_le_iff _ _).mpr (h i j hij)))

theorem discretize_strictlyIncreasing_of_gaps (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value}
    (h : ∀ i : Fin (n - 1), schedule.stepNanos ≤ adjacentNanoGaps s.timestamps i) :
    StrictlyIncreasing (schedule.discretize s).timestamps := by
  apply (strictlyIncreasing_iff_adjacentTickGaps_pos _).mpr
  intro i
  have hg := h i
  simp only [adjacentNanoGaps, nanoDiff] at hg
  have hlt : schedule.binIndexOf (s.timestamps (Operations.segmentLeft i)) <
      schedule.binIndexOf (s.timestamps (Operations.segmentRight i)) :=
    binIndexOf_lt_of_step_le schedule hg
  have ht : (schedule.floorTickOf (s.timestamps (Operations.segmentLeft i))).ticks <
      (schedule.floorTickOf (s.timestamps (Operations.segmentRight i))).ticks :=
    (atIndex_lt_iff schedule _ _).mpr hlt
  change 0 < (schedule.floorTickOf (s.timestamps (Operations.segmentRight i))).ticks -
    (schedule.floorTickOf (s.timestamps (Operations.segmentLeft i))).ticks
  omega

theorem discretizeExact?_eq_some_iff (schedule : TickSchedule kind unit)
    {s : Series n (Ticks kind source) Value} {s' : Series n (Ticks kind unit) Value} :
    schedule.discretizeExact? s = some s' ↔
      schedule.IsSparseOnNanos s ∧ s' = schedule.discretize s := by
  unfold TickSchedule.discretizeExact?
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨indices, htrav, rfl⟩
    have hidx : ∀ i, (schedule.atIndex (indices i)).denote = (s.timestamps i).denote := fun i =>
      (exactIndexOf?_eq_some_iff schedule (s.timestamps i) (indices i)).mp
        (traverseFinOption_eq_some_iff.mp htrav i)
    refine ⟨fun i => (onGridNanos_iff_exists schedule _).mpr ⟨indices i, hidx i⟩, ?_⟩
    refine series_ext' (funext fun i => ?_) rfl
    change schedule.atIndex (indices i) = schedule.floorTickOf (s.timestamps i)
    have hbin : schedule.binIndexOf (s.timestamps i) = indices i := by
      apply (binIndexOf_eq_iff schedule _ _).mpr
      unfold TickSchedule.InBinNanos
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
