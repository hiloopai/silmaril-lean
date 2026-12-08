module

public import Silmaril.Data.TimeSeries.Datetime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Silmaril.Data.TimeSeries.Grid.Thms
import Silmaril.Data.TimeSeries.Operations.Thms
import Silmaril.Numeric.Duration.Fixed.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Numeric.UnixRepresentation.Thms
import Silmaril.Proofs.Data.TimeSeries.Datetime.Coordinates

public section

namespace Silmaril.Proofs.Data.TimeSeries.Datetime

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Datetime
open Silmaril.Numeric.Timestamp
open Silmaril.Numeric.UnixRepresentation (WordFormat)
open Silmaril.Numeric.Duration

variable {kind : Kind} {unit source : TickUnit}

/-! ## `TickSchedule` algebra and shared `Grid.PosTickGrid` agreement -/

theorem atIndex_ticks_eq (schedule : TickSchedule kind unit) (k : Int) :
    (schedule.atIndex k).ticks = schedule.origin.ticks + k * schedule.step :=
  Grid.TickGrid.atInt_int schedule.toUnitGrid.toTickGrid k

theorem atIndex_zero (schedule : TickSchedule kind unit) :
    schedule.atIndex 0 = schedule.origin := by
  cases schedule with | mk orig step hpos =>
  cases orig
  simp [TickSchedule.atIndex, TickSchedule.toUnitGrid]

theorem atIndex_add (schedule : TickSchedule kind unit) (k m : Int) :
    (schedule.atIndex (k + m)).ticks = (schedule.atIndex k).ticks + m * schedule.step := by
  rw [atIndex_ticks_eq, atIndex_ticks_eq]
  ring

theorem atIndex_denote (schedule : TickSchedule kind unit) (k : Int) :
    (schedule.atIndex k).denote = schedule.denote.atIndex k := by
  apply (epochNanos_eq_iff _ _).mp
  rw [epochNanos_denote]
  change (schedule.atIndex k).ticks * unit.nanosecondsPerTick =
    (schedule.denote.atIndex k).ticks * 1
  rw [atIndex_ticks_eq, atIndex_ticks_eq]
  simp only [TickSchedule.denote, Ticks.denote, TickSchedule.stepNanos]
  ring

theorem epochNanos_atIndex_eq_toNanoGrid (schedule : TickSchedule kind unit) (k : Int) :
    epochNanos (schedule.atIndex k) = schedule.toNanoGrid.atInt k := by
  rw [Grid.TickGrid.atInt_int]
  simp only [epochNanos, Ticks.denote, TickSchedule.toNanoGrid, TickSchedule.stepNanos]
  rw [atIndex_ticks_eq]
  ring

theorem times_eq_atIndex (schedule : TickSchedule kind unit) (n : Nat) (i : Fin n) :
    schedule.times n i = schedule.atIndex i.val := by
  simp only [TickSchedule.times, TickSchedule.atIndex, Grid.TickGrid.schedule,
    Grid.TickGrid.atNat_eq_atInt]

theorem epochNanos_times_eq_toNanoGrid (schedule : TickSchedule kind unit) (n : Nat) :
    (fun i => epochNanos (schedule.times n i)) = schedule.toNanoGrid.schedule n := by
  funext i
  rw [times_eq_atIndex, epochNanos_atIndex_eq_toNanoGrid]
  exact (Grid.TickGrid.atNat_eq_atInt schedule.toNanoGrid.toTickGrid i.val).symm

theorem epochNanos_select_eq_toNanoGrid (schedule : TickSchedule kind unit) {n : Nat}
    (indices : Fin n → Int) :
    (fun i => epochNanos (schedule.select indices i)) = schedule.toNanoGrid.selectInt indices := by
  funext i
  exact epochNanos_atIndex_eq_toNanoGrid schedule (indices i)

theorem toEpochNanos_ofSchedule {n : Nat} {Value : Type*}
    (schedule : TickSchedule kind unit) (values : Fin n → Value) :
    toEpochNanos (schedule.ofSchedule values) = schedule.toNanoGrid.expandSeries values := by
  change Series.ofColumns (fun i => epochNanos (schedule.times n i)) values =
    Series.ofColumns (schedule.toNanoGrid.schedule n) values
  rw [epochNanos_times_eq_toNanoGrid]

theorem atIndex_lt_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks < (schedule.atIndex k₂).ticks ↔ k₁ < k₂ :=
  schedule.toUnitGrid.strictMono_atInt.lt_iff_lt

theorem atIndex_le_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks ≤ (schedule.atIndex k₂).ticks ↔ k₁ ≤ k₂ :=
  schedule.toUnitGrid.strictMono_atInt.le_iff_le

theorem atIndex_injective (schedule : TickSchedule kind unit) :
    Function.Injective schedule.atIndex :=
  fun _ _ h => schedule.toUnitGrid.strictMono_atInt.injective (congrArg Ticks.ticks h)

theorem tickDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    tickDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.step := by
  simp only [tickDiff, atIndex_ticks_eq]
  ring

theorem nanoDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    nanoDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.stepNanos := by
  change epochNanos (schedule.atIndex k₂) - epochNanos (schedule.atIndex k₁) = _
  rw [epochNanos_atIndex_eq_toNanoGrid, epochNanos_atIndex_eq_toNanoGrid,
    Grid.TickGrid.atInt_int, Grid.TickGrid.atInt_int]
  simp only [TickSchedule.toNanoGrid]
  ring

theorem epochSeconds_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    epochSeconds (schedule.atIndex k) =
      epochSeconds schedule.origin + (k : ℝ) * schedule.stepSeconds := by
  rw [epochSeconds_eq_epochNanos_div, epochNanos_atIndex_eq_toNanoGrid,
    Grid.TickGrid.atInt_int]
  simp only [TickSchedule.toNanoGrid, epochSeconds, TickSchedule.stepSeconds,
    Int.cast_add, Int.cast_mul]
  ring

theorem toSecondsGrid_atInt (schedule : TickSchedule kind unit) (k : Int) :
    schedule.toSecondsGrid.atInt k = epochSeconds (schedule.atIndex k) := by
  rw [Grid.TickGrid.atInt_real, epochSeconds_atIndex]
  rfl

theorem toSecondsGrid_atInt_eq_toNanoGrid (schedule : TickSchedule kind unit) (k : Int) :
    schedule.toSecondsGrid.atInt k = schedule.toNanoGrid.toReal.atInt k / 1000000000 := by
  rw [toSecondsGrid_atInt, Grid.PosTickGrid.toReal_atInt, epochSeconds_eq_epochNanos_div,
    epochNanos_atIndex_eq_toNanoGrid]

theorem toSecondsGrid_schedule (schedule : TickSchedule kind unit) (n : Nat) :
    schedule.toSecondsGrid.schedule n = fun i => epochSeconds (schedule.times n i) := by
  funext i
  rw [times_eq_atIndex, Grid.TickGrid.schedule, Grid.TickGrid.atNat_eq_atInt,
    toSecondsGrid_atInt]

theorem ofFixedDuration?_eq_some_iff (origin : Ticks kind unit)
    {period : Fixed.Period} {repr : Fixed.Representation} (d : Fixed.Value period repr)
    (schedule : TickSchedule kind unit) :
    TickSchedule.ofFixedDuration? origin d = some schedule ↔
      schedule.origin = origin ∧ d.SameDuration schedule.stepDuration := by
  unfold TickSchedule.ofFixedDuration?
  cases hconv : d.convert (Fixed.Period.ofUnit unit) (.unbounded .signed) .exact with
  | error e =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ hsame
    let res : Fixed.Value (Fixed.Period.ofUnit unit) (.unbounded .signed) :=
      ⟨schedule.step, ⟨(fun h => nomatch h), trivial⟩⟩
    have hsame' : d.SameDuration res := hsame
    have hok := Fixed.Value.convert_exact_eq_ok_iff.mpr hsame'
    rw [hok] at hconv
    contradiction
  | ok converted =>
    have hsame_conv : d.SameDuration converted := Fixed.Value.convert_exact_eq_ok_iff.mp hconv
    dsimp only
    by_cases hpos : 0 < converted.ticks
    · simp only [dite_eq_left hpos, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, hsame_conv⟩
      · rintro ⟨horig, hsame⟩
        have hscaled : converted.ticks * (Fixed.Period.ofUnit unit).numerator =
            schedule.step * (Fixed.Period.ofUnit unit).numerator := by
          have h1 : d.scaled * 1 = converted.scaled * period.denominator := hsame_conv
          have h2 : d.scaled * 1 = schedule.stepDuration.scaled * period.denominator := hsame
          have h3 : converted.scaled * period.denominator =
              schedule.stepDuration.scaled * period.denominator := by omega
          exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt period.denominator_pos) h3
        have hstep : converted.ticks = schedule.step :=
          Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Fixed.Period.ofUnit unit).numerator_pos) hscaled
        cases schedule
        simp only at horig hstep
        subst horig; subst hstep; rfl
    · simp only [dite_eq_right hpos, reduceCtorEq, false_iff, not_and]
      intro _ hsame
      have hscaled : converted.ticks * (Fixed.Period.ofUnit unit).numerator =
          schedule.step * (Fixed.Period.ofUnit unit).numerator := by
        have h1 : d.scaled * 1 = converted.scaled * period.denominator := hsame_conv
        have h2 : d.scaled * 1 = schedule.stepDuration.scaled * period.denominator := hsame
        have h3 : converted.scaled * period.denominator =
            schedule.stepDuration.scaled * period.denominator := by omega
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt period.denominator_pos) h3
      have hstep : converted.ticks = schedule.step :=
        Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Fixed.Period.ofUnit unit).numerator_pos) hscaled
      exact hpos (hstep ▸ schedule.step_pos)

theorem ofFixedDuration?_stepDuration (schedule : TickSchedule kind unit) :
    TickSchedule.ofFixedDuration? schedule.origin schedule.stepDuration = some schedule :=
  (ofFixedDuration?_eq_some_iff schedule.origin schedule.stepDuration schedule).mpr ⟨rfl, rfl⟩

/-! ## Bridges to `Data.TimeSeries.Operations` and `Grid` schedules -/

theorem epochSeconds_times (schedule : TickSchedule kind unit) (n : Nat) :
    (fun i => epochSeconds (schedule.times n i)) =
      Operations.uniformTimes (epochSeconds schedule.origin) schedule.stepSeconds n := by
  rw [← toSecondsGrid_schedule]
  exact Grid.TickGrid.schedule_real_eq_uniformTimes schedule.toSecondsGrid.toTickGrid n

theorem forwardDiff_epochSeconds {n : Nat} (times : Fin n → Ticks kind unit) (i : Fin (n - 1)) :
    Operations.forwardDiff (fun j => epochSeconds (times j)) i =
      (nanoDiff (times (Operations.segmentLeft i)) (times (Operations.segmentRight i)) : ℝ) /
        1000000000 :=
  epochSeconds_sub (times (Operations.segmentLeft i)) (times (Operations.segmentRight i))

theorem forwardDiff_epochSeconds_sameUnit {n : Nat} (times : Fin n → Ticks kind unit)
    (i : Fin (n - 1)) :
    Operations.forwardDiff (fun j => epochSeconds (times j)) i =
      (tickDiff (times (Operations.segmentLeft i)) (times (Operations.segmentRight i)) : ℝ) *
        unitSeconds unit :=
  epochSeconds_sub_sameUnit (times (Operations.segmentLeft i)) (times (Operations.segmentRight i))

theorem forwardSlope?_ofSchedule {n : Nat} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (schedule : TickSchedule kind unit) (x : Fin n → A) (i : Fin (n - 1)) :
    Operations.forwardSlope? (toEpochSeconds (schedule.ofSchedule x)).timestamps x i =
      some (schedule.stepSeconds⁻¹ • Operations.forwardDiff x i) := by
  change Operations.forwardSlope? (fun j => epochSeconds (schedule.times n j)) x i = _
  rw [epochSeconds_times]
  exact Operations.forwardSlope?_uniform (epochSeconds schedule.origin) schedule.stepSeconds
    schedule.stepSeconds_pos.ne' x i

theorem exactIndex?_eq_some_iff (schedule : TickSchedule kind unit) (t : Ticks kind unit)
    (k : Int) :
    schedule.exactIndex? t = some k ↔ schedule.atIndex k = t := by
  rw [TickSchedule.exactIndex?, Grid.PosTickGrid.edivExactIndex?_eq_some_iff]
  cases t
  simp [TickSchedule.atIndex]

theorem exactIndexOf?_eq_some_iff (schedule : TickSchedule kind unit) (t : Ticks kind source)
    (k : Int) :
    schedule.exactIndexOf? t = some k ↔ (schedule.atIndex k).denote = t.denote := by
  rw [TickSchedule.exactIndexOf?, Grid.PosTickGrid.edivExactIndex?_eq_some_iff,
    ← epochNanos_atIndex_eq_toNanoGrid]
  cases h1 : (schedule.atIndex k).denote
  cases h2 : t.denote
  simp [epochNanos, h1, h2]

theorem strictMono_times (schedule : TickSchedule kind unit) (n : Nat) :
    StrictMono (fun i : Fin n => (schedule.times n i).ticks) :=
  schedule.toUnitGrid.strictMono_schedule n

theorem strictMono_select_iff {n : Nat} (schedule : TickSchedule kind unit)
    (indices : Fin n → Int) :
    StrictMono (fun i => (schedule.select indices i).ticks) ↔ StrictMono indices :=
  schedule.toUnitGrid.strictMono_selectInt_iff indices

theorem strictMono_epochSeconds {n : Nat} {times : Fin n → Ticks kind unit}
    (hinc : StrictMono (fun i => (times i).ticks)) :
    StrictMono (fun i => epochSeconds (times i)) :=
  fun i j hij => (epochSeconds_lt_iff (times i) (times j)).mpr (hinc hij)

theorem strictMono_forwardSlope?_isSome {n : Nat} {A : Type*}
    [AddCommGroup A] [Module ℝ A] {times : Fin n → Ticks kind unit}
    (hinc : StrictMono (fun i => (times i).ticks)) (x : Fin n → A) (i : Fin (n - 1)) :
    (Operations.forwardSlope? (fun j => epochSeconds (times j)) x i).isSome = true := by
  cases hs : Operations.forwardSlope? (fun j => epochSeconds (times j)) x i with
  | some _ => rfl
  | none =>
    have heq := (Operations.forwardSlope?_eq_none_iff _ _ _).mp hs
    have hlt : Operations.segmentLeft i < Operations.segmentRight i :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
    have hsec : epochSeconds (times (Operations.segmentLeft i)) <
        epochSeconds (times (Operations.segmentRight i)) :=
      strictMono_epochSeconds hinc hlt
    exact absurd heq (ne_of_gt hsec)

theorem strictMono_interpolateGrid?_sample {n : Nat} {A : Type*}
    [AddCommGroup A] [Module ℝ A] {times : Fin n → Ticks kind unit}
    (hinc : StrictMono (fun i => (times i).ticks)) (x : Fin n → A) (i : Fin n) :
    Operations.interpolateGrid? (fun j => epochSeconds (times j)) x (epochSeconds (times i)) =
      some (x i) :=
  Operations.interpolateGrid?_sample (fun j => epochSeconds (times j)) x
    (strictMono_epochSeconds hinc).injective i

theorem strictSchedule_ofEpochNanos_strictMono {n : Nat} (kind : Kind)
    (s : Grid.StrictSchedule n ℤ) :
    StrictMono (fun i => epochSeconds (ofEpochNanos kind (s.times i))) :=
  strictMono_epochSeconds (times := fun i => ofEpochNanos kind (s.times i)) s.strictMono

theorem gapSchedule_ofEpochNanos_forwardDiff {k : Nat} (kind : Kind)
    (g : Grid.GapSchedule k ℤ) (i : Fin k) :
    Operations.forwardDiff (fun j => epochSeconds (ofEpochNanos kind (g.toTimes j))) i =
      (g.gaps i : ℝ) / 1000000000 := by
  rw [forwardDiff_epochSeconds]
  have hgap : nanoDiff (ofEpochNanos kind (g.toTimes (Operations.segmentLeft i)))
      (ofEpochNanos kind (g.toTimes (Operations.segmentRight i))) = g.gaps i := by
    change epochNanos (ofEpochNanos kind _) - epochNanos (ofEpochNanos kind _) = g.gaps i
    rw [epochNanos_ofEpochNanos, epochNanos_ofEpochNanos]
    exact Grid.forwardDiff_ofGaps g.start g.gaps i
  rw [hgap]

/-! ## Bounded-word schedule overflow laws -/

theorem atIndexBounded_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (k : Int) (payload : format.Payload) :
    schedule.atIndexBounded format k = .ok payload ↔
      format.decode kind unit payload = schedule.atIndex k := by
  unfold TickSchedule.atIndexBounded
  rw [WordFormat.encode_exact_eq_ok_iff]
  constructor
  · intro h
    exact ((epochNanos_eq_iff _ _).mp (congrArg Ticks.ticks h)).symm
  · intro h
    rw [h]

theorem atIndexBounded_eq_outOfRange_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (k : Int) :
    schedule.atIndexBounded format k = .error .outOfRange ↔
      ¬ format.InRange (schedule.atIndex k).ticks := by
  unfold TickSchedule.atIndexBounded
  rw [WordFormat.encode_eq_outOfRange_iff]
  have hq : Silmaril.Numeric.UnixRepresentation.quantize (schedule.atIndex k) unit .exact =
      some (schedule.atIndex k) :=
    Ticks.rescale_eq_some_iff.mpr rfl
  simp [hq]

theorem timesBounded_eq_ok_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    {n : Nat} (payloads : Fin n → format.Payload) :
    schedule.timesBounded format n = .ok payloads ↔
      ∀ i, format.decode kind unit (payloads i) = schedule.times n i := by
  unfold TickSchedule.timesBounded
  rw [traverseFinExcept_eq_ok_iff]
  constructor
  · intro h i
    rw [times_eq_atIndex]
    exact (atIndexBounded_eq_ok_iff schedule format i.val (payloads i)).mp (h i)
  · intro h i
    exact (atIndexBounded_eq_ok_iff schedule format i.val (payloads i)).mpr
      (by rw [← times_eq_atIndex]; exact h i)

theorem timesBounded_exists_iff (schedule : TickSchedule kind unit) (format : WordFormat)
    (n : Nat) :
    (∃ payloads, schedule.timesBounded format n = .ok payloads) ↔
      ∀ i : Fin n, format.InRange (schedule.atIndex i.val).ticks := by
  unfold TickSchedule.timesBounded
  rw [traverseFinExcept_exists_iff]
  constructor
  · intro h i
    rcases h i with ⟨p, hp⟩
    have heq := (atIndexBounded_eq_ok_iff schedule format i.val p).mp hp
    rw [← heq]
    exact WordFormat.toInt_inRange p
  · intro h i
    have hi := h i
    refine ⟨format.ofInt (schedule.atIndex i.val).ticks hi, ?_⟩
    apply (atIndexBounded_eq_ok_iff schedule format i.val _).mpr
    simp only [WordFormat.decode, WordFormat.toInt_ofInt hi]

theorem timesBounded_exists_iff_endpoints (schedule : TickSchedule kind unit)
    (format : WordFormat) {n : Nat} (hn : 0 < n) :
    (∃ payloads, schedule.timesBounded format n = .ok payloads) ↔
      format.InRange schedule.origin.ticks ∧
        format.InRange (schedule.atIndex (n - 1 : Nat)).ticks := by
  rw [timesBounded_exists_iff]
  constructor
  · intro h
    have h0 := h ⟨0, hn⟩
    have hlast := h ⟨n - 1, by omega⟩
    rw [show ((⟨0, hn⟩ : Fin n).val : Int) = 0 from rfl, atIndex_zero] at h0
    exact ⟨h0, hlast⟩
  · rintro ⟨h0, hlast⟩ i
    have hlo : schedule.origin.ticks ≤ (schedule.atIndex i.val).ticks := by
      rw [← atIndex_zero schedule]
      exact (atIndex_le_iff schedule 0 i.val).mpr (Int.natCast_nonneg i.val)
    have hhi : (schedule.atIndex i.val).ticks ≤ (schedule.atIndex (n - 1 : Nat)).ticks :=
      (atIndex_le_iff schedule i.val (n - 1 : Nat)).mpr (Int.ofNat_le.mpr (by omega))
    exact ⟨le_trans h0.1 hlo, le_trans hhi hlast.2⟩

end Silmaril.Proofs.Data.TimeSeries.Datetime
