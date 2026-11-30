module

public import Silmaril.Numeric.GNSS.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.GNSS

open Silmaril.Numeric.GNSS
open Silmaril.Numeric.TimeScale (GPS TAI taiGPS gpsEpochTAI)

theorem ofSeconds_seconds {axis : Axis} (tag : WeekTime axis) :
    WeekTime.ofSeconds axis tag.seconds = tag := by
  have hfloor : Int.floor (tag.seconds / 604800) = tag.week := by
    refine Int.floor_eq_iff.mpr ⟨(le_div_iff₀ (by norm_num)).mpr ?_,
      (div_lt_iff₀ (by norm_num)).mpr ?_⟩
    · exact le_add_of_nonneg_right tag.tow_nonneg
    · unfold WeekTime.seconds
      linarith [tag.tow_lt_week]
  apply WeekTime.ext
  · exact hfloor
  · change tag.seconds - (Int.floor (tag.seconds / 604800) : ℝ) * 604800 = tag.tow
    rw [hfloor]
    simp [WeekTime.seconds]

theorem toTAI_ofTAI (axis : Axis) (t : TAI) :
    (WeekTime.ofTAI axis t).toTAI = t := by
  cases t with
  | mk seconds =>
    apply congrArg Silmaril.Numeric.TimeScale.Reading.mk
    change (Int.floor ((seconds - axis.epochTAI.seconds) / 604800) : ℝ) * 604800 +
      ((seconds - axis.epochTAI.seconds) -
        (Int.floor ((seconds - axis.epochTAI.seconds) / 604800) : ℝ) * 604800) +
      axis.epochTAI.seconds = seconds
    ring

theorem ofTAI_toTAI {axis : Axis} (tag : WeekTime axis) :
    WeekTime.ofTAI axis tag.toTAI = tag := by
  unfold WeekTime.ofTAI WeekTime.toTAI
  rw [add_sub_cancel_right]
  exact ofSeconds_seconds tag

theorem ofGPS_seconds (axis : Axis) (g : GPS) :
    (WeekTime.ofGPS axis g).seconds =
      g.seconds - (axis.epochTAI.seconds - gpsEpochTAI.seconds) := by
  let s := (taiGPS.symm g).seconds - axis.epochTAI.seconds
  change (WeekTime.ofSeconds axis s).seconds = _
  have hs : (WeekTime.ofSeconds axis s).seconds = s := add_sub_cancel _ _
  rw [hs]
  change g.seconds + gpsEpochTAI.seconds - axis.epochTAI.seconds = _
  ring

theorem encode_value (field : WeekField) (week : Int) :
    ((WeekResidue.encode field week).value : Int) = week % (field.modulus : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt field.modulus_pos))

private theorem residue_lt {field : WeekField} (r : WeekResidue field) :
    (r.value : Int) < (field.modulus : Int) :=
  Int.ofNat_lt.mpr r.isLt

private theorem first_bounds {field : WeekField} (r : WeekResidue field) (start : Int) :
    start ≤ r.firstAtOrAfter start ∧ r.firstAtOrAfter start < start + (field.modulus : Int) := by
  have hn := Int.emod_nonneg ((r.value : Int) - start) (ne_of_gt field.modulus_pos)
  have hl := Int.emod_lt_of_pos ((r.value : Int) - start) field.modulus_pos
  unfold WeekResidue.firstAtOrAfter
  omega

private theorem first_residue {field : WeekField} (r : WeekResidue field) (start : Int) :
    r.firstAtOrAfter start % (field.modulus : Int) = (r.value : Int) := by
  rw [← Int.emod_eq_of_lt (Int.natCast_nonneg r.value) (residue_lt r)]
  apply (Int.emod_sub_cancel_right start).mp
  simp [WeekResidue.firstAtOrAfter]

private theorem first_le {field : WeekField} (r : WeekResidue field) {start week : Int}
    (hstart : start ≤ week) (hweek : week % (field.modulus : Int) = (r.value : Int)) :
    r.firstAtOrAfter start ≤ week := by
  have hmod := (Int.emod_sub_cancel_right start).mpr
    (hweek.trans (Int.emod_eq_of_lt (Int.natCast_nonneg r.value) (residue_lt r)).symm)
  have hnonneg : 0 ≤ (week - start) / (field.modulus : Int) * (field.modulus : Int) :=
    mul_nonneg (Int.ediv_nonneg (by omega) field.modulus_pos.le) field.modulus_pos.le
  have hdiv := Int.emod_add_ediv_mul (week - start) (field.modulus : Int)
  unfold WeekResidue.firstAtOrAfter
  omega

private theorem same_residue_eq {field : WeekField} {a b : Int}
    (hmod : a % (field.modulus : Int) = b % (field.modulus : Int))
    (hle : b ≤ a) (hlt : a < b + (field.modulus : Int)) : a = b := by
  have hzero := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hzero
  omega

theorem lift_spec {field : WeekField} (r : WeekResidue field) (era : WeekEra field.axis) :
    match r.lift era with
    | .none => ∀ week, ¬ r.Matches era week
    | .unique week => r.Matches era week ∧ ∀ other, r.Matches era other → other = week
    | .ambiguous first second =>
        r.Matches era first ∧ r.Matches era second ∧ first < second ∧
        ∀ week, r.Matches era week → week = first ∨ second ≤ week := by
  let first := r.firstAtOrAfter era.start
  have hbounds := first_bounds r era.start
  have hres := first_residue r era.start
  have hfirst (week : Int) (hw : r.Matches era week) : first ≤ week := first_le r hw.1.1 hw.2
  have hgap (week : Int) (hw : r.Matches era week) (hlt : week < first + (field.modulus : Int)) :
      week = first := same_residue_eq (hw.2.trans hres.symm) (hfirst week hw) hlt
  change (match (if era.stop ≤ first then WeekLift.none
      else if era.stop ≤ first + (field.modulus : Int) then .unique first
      else .ambiguous first (first + (field.modulus : Int))) with
    | .none => ∀ week, ¬ r.Matches era week
    | .unique week => r.Matches era week ∧ ∀ other, r.Matches era other → other = week
    | .ambiguous a b => r.Matches era a ∧ r.Matches era b ∧ a < b ∧
        ∀ week, r.Matches era week → week = a ∨ b ≤ week)
  by_cases hstop : era.stop ≤ first
  · rw [ite_eq_left hstop]
    intro week hw
    exact (not_lt_of_ge (hstop.trans (hfirst week hw))) hw.1.2
  · rw [ite_eq_right hstop]
    have hm : r.Matches era first := ⟨⟨hbounds.1, lt_of_not_ge hstop⟩, hres⟩
    by_cases hnext : era.stop ≤ first + (field.modulus : Int)
    · rw [ite_eq_left hnext]
      exact ⟨hm, fun week hw => hgap week hw (lt_of_lt_of_le hw.1.2 hnext)⟩
    · rw [ite_eq_right hnext]
      have hlt : first < first + (field.modulus : Int) := lt_add_of_pos_right _ field.modulus_pos
      have hsecond : r.Matches era (first + (field.modulus : Int)) :=
        ⟨⟨hbounds.1.trans hlt.le, lt_of_not_ge hnext⟩, by simpa only [Int.add_emod_right] using hres⟩
      exact ⟨hm, hsecond, hlt, fun week hw =>
        or_iff_not_imp_right.mpr fun hn => hgap week hw (lt_of_not_ge hn)⟩

theorem lift_unique_iff {field : WeekField} (r : WeekResidue field) (era : WeekEra field.axis)
    (week : Int) : r.lift era = .unique week ↔
      r.Matches era week ∧ ∀ other, r.Matches era other → other = week := by
  have h := lift_spec r era
  cases hh : r.lift era with
  | none =>
    rw [hh] at h
    constructor
    · intro he
      cases he
    · intro hw
      exact False.elim (h week hw.1)
  | unique w =>
    rw [hh] at h
    constructor
    · intro he
      cases he
      exact h
    · intro hw
      rw [hw.2 w h.1]
  | ambiguous a b =>
    rw [hh] at h
    constructor
    · intro he
      cases he
    · intro hw
      exact False.elim (h.2.2.1.ne ((hw.2 a h.1).trans (hw.2 b h.2.1).symm))

theorem matches_unique_of_width {field : WeekField} (r : WeekResidue field)
    {era : WeekEra field.axis} (hwidth : era.stop - era.start ≤ (field.modulus : Int))
    {a b : Int} (ha : r.Matches era a) (hb : r.Matches era b) : a = b := by
  have hmod := ha.2.trans hb.2.symm
  have ⟨ha₁, ha₂⟩ := ha.1
  have ⟨hb₁, hb₂⟩ := hb.1
  rcases le_total b a with h | h
  · exact same_residue_eq hmod h (by omega)
  · exact (same_residue_eq hmod.symm h (by omega)).symm

theorem tow_ofSeconds_seconds {field : TOWField} (count : TOWCount field) :
    TOWCount.ofSeconds? field count.seconds = some count := by
  have h := count.isLt
  cases field <;>
    simp [TOWCount.ofSeconds?, TOWCount.ofNat?, TOWCount.seconds, TOWField.step, h, Nat.mod_one] <;>
    rfl

theorem tow_seconds_of_ofSeconds {field : TOWField} {seconds : Nat} {count : TOWCount field}
    (h : TOWCount.ofSeconds? field seconds = some count) : count.seconds = seconds := by
  unfold TOWCount.ofSeconds? TOWCount.ofNat? at h
  split at h <;> try contradiction
  rename_i hgrid
  split at h <;> try contradiction
  cases h
  simpa only [TOWCount.seconds, Nat.mul_comm, hgrid, zero_add] using
    (Nat.mod_add_div seconds field.step)

theorem b1c_ofSeconds_seconds (tow : B1CTOW) : B1CTOW.ofSeconds? tow.seconds = some tow := by
  rcases tow with ⟨⟨hour, hHour⟩, ⟨count, hCount⟩⟩
  have hq : (hour * 3600 + count * 18) / 3600 = hour := by omega
  have hr : count * 18 % 3600 / 18 = count := by omega
  have hgrid : (hour * 3600 + count * 18) % 18 = 0 := by omega
  simp [B1CTOW.ofSeconds?, B1CTOW.seconds, hq, hr, hgrid, hHour]

theorem b1c_seconds_of_ofSeconds {seconds : Nat} {tow : B1CTOW}
    (h : B1CTOW.ofSeconds? seconds = some tow) : tow.seconds = seconds := by
  unfold B1CTOW.ofSeconds? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  change seconds / 3600 * 3600 + (seconds % 3600 / 18) * 18 = seconds
  omega

end Silmaril.Proofs.Numeric.GNSS
