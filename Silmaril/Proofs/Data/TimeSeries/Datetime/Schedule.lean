module

public import Silmaril.Data.TimeSeries.Datetime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

/-! ## `TickSchedule` algebra and coordinate bridges -/

theorem atIndex_zero (schedule : TickSchedule kind unit) :
    schedule.atIndex 0 = schedule.origin := by
  cases schedule with | mk orig step hpos =>
  cases orig
  simp [TickSchedule.atIndex]

theorem atIndex_add (schedule : TickSchedule kind unit) (k m : Int) :
    (schedule.atIndex (k + m)).ticks = (schedule.atIndex k).ticks + m * schedule.step := by
  simp only [TickSchedule.atIndex, Int.add_mul, Int.add_assoc]

theorem atIndex_denote (schedule : TickSchedule kind unit) (k : Int) :
    (schedule.atIndex k).denote = schedule.denote.atIndex k := by
  simp only [TickSchedule.atIndex, TickSchedule.denote, TickSchedule.stepNanos, Ticks.denote]
  congr 1
  ring

theorem atIndex_lt_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks < (schedule.atIndex k₂).ticks ↔ k₁ < k₂ := by
  simp only [TickSchedule.atIndex]
  constructor
  · intro h
    have hmul : k₁ * schedule.step < k₂ * schedule.step := by omega
    exact (Int.mul_lt_mul_right schedule.step_pos).mp hmul
  · intro h
    have hmul : k₁ * schedule.step < k₂ * schedule.step :=
      (Int.mul_lt_mul_right schedule.step_pos).mpr h
    omega

theorem atIndex_le_iff (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    (schedule.atIndex k₁).ticks ≤ (schedule.atIndex k₂).ticks ↔ k₁ ≤ k₂ := by
  simp only [TickSchedule.atIndex]
  constructor
  · intro h
    have hmul : k₁ * schedule.step ≤ k₂ * schedule.step := by omega
    exact (Int.mul_le_mul_right schedule.step_pos).mp hmul
  · intro h
    have hmul : k₁ * schedule.step ≤ k₂ * schedule.step :=
      (Int.mul_le_mul_right schedule.step_pos).mpr h
    omega

theorem atIndex_injective (schedule : TickSchedule kind unit) :
    Function.Injective schedule.atIndex := by
  intro k₁ k₂ h
  have ht : (schedule.atIndex k₁).ticks = (schedule.atIndex k₂).ticks := congrArg Ticks.ticks h
  have hle₁ := (atIndex_le_iff schedule k₁ k₂).mp (le_of_eq ht)
  have hle₂ := (atIndex_le_iff schedule k₂ k₁).mp (le_of_eq ht.symm)
  omega

theorem tickDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    tickDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.step := by
  simp only [tickDiff, TickSchedule.atIndex]
  ring

theorem nanoDiff_atIndex (schedule : TickSchedule kind unit) (k₁ k₂ : Int) :
    nanoDiff (schedule.atIndex k₁) (schedule.atIndex k₂) = (k₂ - k₁) * schedule.stepNanos := by
  simp only [nanoDiff, TickSchedule.atIndex, TickSchedule.stepNanos, Ticks.denote]
  ring

theorem epochSeconds_atIndex (schedule : TickSchedule kind unit) (k : Int) :
    epochSeconds (schedule.atIndex k) =
      epochSeconds schedule.origin + (k : ℝ) * schedule.stepSeconds := by
  simp only [epochSeconds, TickSchedule.atIndex, TickSchedule.stepSeconds, TickSchedule.stepNanos,
    Ticks.denote, Int.cast_add, Int.cast_mul]
  ring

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

/-! ## Bridges to `Data.TimeSeries.Operations` -/

theorem epochSeconds_times (schedule : TickSchedule kind unit) (n : Nat) :
    (fun i => epochSeconds (schedule.times n i)) =
      Operations.uniformTimes (epochSeconds schedule.origin) schedule.stepSeconds n := by
  funext i
  simp only [TickSchedule.times, Operations.uniformTimes, epochSeconds_atIndex, Int.cast_natCast]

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
  dsimp only [TickSchedule.exactIndex?]
  by_cases hrem : (t.ticks - schedule.origin.ticks) % schedule.step = 0
  · simp only [ite_eq_left hrem, Option.some.injEq]
    constructor
    · intro hk
      cases t with | mk ticks =>
      dsimp only at hrem hk
      simp only [TickSchedule.atIndex]
      congr 1
      have hmul := Int.ediv_mul_cancel_of_emod_eq_zero hrem
      rw [← hk]
      omega
    · rintro rfl
      have hsub : schedule.origin.ticks + k * schedule.step - schedule.origin.ticks =
          k * schedule.step := by ring
      change (schedule.origin.ticks + k * schedule.step - schedule.origin.ticks) / schedule.step = k
      rw [hsub, Int.mul_ediv_cancel k (Int.ne_of_gt schedule.step_pos)]
  · simp only [ite_eq_right hrem, reduceCtorEq, false_iff]
    rintro rfl
    apply hrem
    have hsub : schedule.origin.ticks + k * schedule.step - schedule.origin.ticks =
        k * schedule.step := by ring
    change (schedule.origin.ticks + k * schedule.step - schedule.origin.ticks) % schedule.step = 0
    rw [hsub]
    exact Int.mul_emod_left k schedule.step

theorem exactIndexOf?_eq_some_iff (schedule : TickSchedule kind unit) (t : Ticks kind source)
    (k : Int) :
    schedule.exactIndexOf? t = some k ↔ (schedule.atIndex k).denote = t.denote := by
  dsimp only [TickSchedule.exactIndexOf?]
  by_cases hrem : (t.denote.ticks - schedule.origin.denote.ticks) % schedule.stepNanos = 0
  · simp only [ite_eq_left hrem, Option.some.injEq]
    constructor
    · intro hk
      rw [atIndex_denote]
      cases hden : t.denote with | mk nanos =>
      simp only [TickSchedule.denote, TickSchedule.atIndex]
      congr 1
      rw [hden] at hrem hk
      dsimp only at hrem hk
      have hmul := Int.ediv_mul_cancel_of_emod_eq_zero hrem
      rw [← hk]
      omega
    · intro hk
      rw [← hk, atIndex_denote]
      have hsub : schedule.origin.denote.ticks + k * schedule.stepNanos -
          schedule.origin.denote.ticks = k * schedule.stepNanos := by ring
      change (schedule.origin.denote.ticks + k * schedule.stepNanos -
          schedule.origin.denote.ticks) / schedule.stepNanos = k
      rw [hsub, Int.mul_ediv_cancel k (Int.ne_of_gt schedule.stepNanos_pos)]
  · simp only [ite_eq_right hrem, reduceCtorEq, false_iff]
    intro hk
    apply hrem
    rw [← hk, atIndex_denote]
    have hsub : schedule.origin.denote.ticks + k * schedule.stepNanos -
        schedule.origin.denote.ticks = k * schedule.stepNanos := by ring
    change (schedule.origin.denote.ticks + k * schedule.stepNanos -
        schedule.origin.denote.ticks) % schedule.stepNanos = 0
    rw [hsub]
    exact Int.mul_emod_left k schedule.stepNanos

theorem strictMono_times (schedule : TickSchedule kind unit) (n : Nat) :
    StrictMono (fun i : Fin n => (schedule.times n i).ticks) :=
  fun i j hij => (atIndex_lt_iff schedule i.val j.val).mpr (Int.ofNat_lt.mpr hij)

theorem strictMono_select_iff {n : Nat} (schedule : TickSchedule kind unit)
    (indices : Fin n → Int) :
    StrictMono (fun i => (schedule.select indices i).ticks) ↔ StrictMono indices := by
  constructor
  · intro h i j hij
    exact (atIndex_lt_iff schedule (indices i) (indices j)).mp (h hij)
  · intro h i j hij
    exact (atIndex_lt_iff schedule (indices i) (indices j)).mpr (h hij)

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
    exact (atIndexBounded_eq_ok_iff schedule format i.val (payloads i)).mp (h i)
  · intro h i
    exact (atIndexBounded_eq_ok_iff schedule format i.val (payloads i)).mpr (h i)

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
