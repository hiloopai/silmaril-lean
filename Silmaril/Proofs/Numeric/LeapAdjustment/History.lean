module

public import Silmaril.Numeric.LeapAdjustment.Defs
import Silmaril.Numeric.UnixClock.Thms
import Mathlib.Tactic.NormNum

public section

namespace Silmaril.Proofs.Numeric.LeapAdjustment

open Silmaril.Numeric.UnixClock Silmaril.Numeric.LeapAdjustment Set

theorem startTAI_eq (h : History) :
    h.startTAI = h.firstDay * 86400 + h.schedule.baseline := by
  have hempty : h.schedule.transitions.filter (· ≤ h.firstDay) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hd
    exact (not_le_of_gt (h.transitions_interior d hm).1) hle
  simp [History.startTAI, Schedule.midnight, Schedule.offset, hempty]

theorem mem_domain_iff (h : History) (t : ℝ) :
    t ∈ h.domain ↔ h.supportsDay (h.schedule.dayAt t) := by
  let s := h.schedule
  have hs : StrictMono (fun d : Int => (s.midnight d : ℝ)) :=
    fun _ _ hd => Int.cast_lt.mpr (s.midnight_strictMono hd)
  have ht := s.dayAt_spec t
  change ((s.midnight h.firstDay : ℝ) ≤ t ∧ t < s.midnight h.endDay) ↔
    (h.firstDay ≤ s.dayAt t ∧ s.dayAt t < h.endDay)
  constructor
  · rintro ⟨hstart, hend⟩
    constructor
    · by_contra! hd
      exact (not_lt_of_ge hstart) (ht.2.trans_le (hs.monotone (by omega)))
    · by_contra! hd
      exact (not_lt_of_ge ((hs.monotone hd).trans ht.1)) hend
  · rintro ⟨hstart, hend⟩
    exact ⟨(hs.monotone hstart).trans ht.1, ht.2.trans_le (hs.monotone (by omega))⟩

theorem offset_succ_eq (s : Schedule) (d : Int) :
    s.offset (d + 1) - s.offset d = s.adjustment (d + 1) := by
  have h := s.midnight_succ d
  simp only [Schedule.midnight, Schedule.dayLength] at h
  omega

theorem adjustment_eq_zero_iff (s : Schedule) (d : Int) :
    s.adjustment d = 0 ↔ d ∉ s.transitions := by
  by_cases hm : d ∈ s.transitions
  · cases he : s.leap d <;> simp [Schedule.adjustment, Leap.seconds, hm, he]
  · simp [Schedule.adjustment, hm]

theorem sharp_eq_of_sameAdjustments {s r : Schedule} (h : SameAdjustments s r) :
    s.sharp = r.sharp := by
  have ht : s.transitions = r.transitions := by
    ext d
    apply not_iff_not.mp
    rw [← adjustment_eq_zero_iff, ← adjustment_eq_zero_iff, h.2 d]
  have hsign (d : Int) (hd : d ∈ s.transitions) : (s.leap d).seconds = (r.leap d).seconds := by
    have hr : d ∈ r.transitions := ht ▸ hd
    simpa only [Schedule.adjustment, ite_eq_left hd, ite_eq_left hr] using h.2 d
  have hm (d : Int) : s.midnight d = r.midnight d := by
    simp only [Schedule.midnight, h.1]
    congr 1
    unfold Schedule.offset
    conv_rhs => rw [← ht]
    exact Finset.sum_congr rfl (fun i hi => hsign i (Finset.mem_filter.mp hi).1)
  funext t
  simp only [Schedule.sharp, h.1]
  congr 1
  conv_rhs => rw [← ht]
  exact Finset.sum_congr rfl (fun d hd => by rw [hsign d hd, hm d])

theorem c71_domain_subset_c72 : iersC71.domain ⊆ iersC72.domain := by
  have h : iersC71.endTAI < iersC72.endTAI := by decide +kernel
  intro t ht
  exact ⟨ht.1, ht.2.trans (Int.cast_lt.mpr h)⟩

private theorem c71_adjustment_eq_zero_of_lt {d : Int} (hd : c71LastInsertionDay < d) :
    iersC71.schedule.adjustment d = 0 := by
  apply (adjustment_eq_zero_iff _ _).2
  simp [iersC71, iersSchedule, c71LastInsertionDay] at *
  omega

theorem c71_lastInsertion : LastInsertion iersC71.schedule c71LastInsertionDay := by
  refine ⟨by decide +kernel, ?_⟩
  intro d hd
  simp [c71_adjustment_eq_zero_of_lt hd]

theorem lastInsertion_of_agreesThrough {s r : Schedule} {day : Int}
    (hr : LastInsertion r day) (hknown : AgreesThrough s r day)
    (hfuture : ∀ d > day, s.adjustment d ≠ 1) : LastInsertion s day :=
  ⟨(hknown.2 day le_rfl).trans hr.1, hfuture⟩

theorem sameAdjustments_c71_iff (s : Schedule) :
    SameAdjustments s iersC71.schedule ↔
      AgreesThrough s iersC71.schedule c71LastInsertionDay ∧
      NoAdjustmentsFrom s (c71LastInsertionDay + 1) := by
  have hzero : NoAdjustmentsFrom iersC71.schedule (c71LastInsertionDay + 1) := by
    intro d hd
    exact c71_adjustment_eq_zero_of_lt (by omega)
  constructor
  · intro h
    exact ⟨⟨h.1, fun d _ => h.2 d⟩, fun d hd => (h.2 d).trans (hzero d hd)⟩
  · rintro ⟨hknown, hfuture⟩
    refine ⟨hknown.1, fun d => ?_⟩
    by_cases hd : d ≤ c71LastInsertionDay
    · exact hknown.2 d hd
    · have h : c71LastInsertionDay + 1 ≤ d := by omega
      exact (hfuture d h).trans (hzero d h).symm

/-- Use the continuous reference coordinate `t ↦ t` on the physical line. -/
theorem unit_adjustment_within_hour (day : Int) (sign : Leap) :
    ∃ s : Schedule, s.adjustment day = sign.seconds ∧
      WithinTolerance LaterResolution5.tolerance univ (fun t => t - s.sharp t) := by
  let s : Schedule := ⟨0, {day}, fun _ => sign⟩
  refine ⟨s, by simp [s, Schedule.adjustment], ?_⟩
  intro t _
  have h : t - s.sharp t = (sign.seconds : ℝ) * Schedule.step (s.midnight day) t := by
    simp [s, Schedule.sharp]
  change |t - s.sharp t| ≤ LaterResolution5.tolerance
  rw [h]
  unfold Schedule.step
  split <;> cases sign <;> norm_num [Leap.seconds, LaterResolution5.tolerance]

end Silmaril.Proofs.Numeric.LeapAdjustment
