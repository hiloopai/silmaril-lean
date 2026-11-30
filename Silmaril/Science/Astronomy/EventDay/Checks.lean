module

public import Silmaril.Science.Astronomy.EventDay.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Synthetic TAI coordinates exercise the contracts with two ten-second cells. -/

namespace Silmaril.Science.Astronomy.EventDay

open Silmaril.Numeric (DayIndex)
open Silmaril.Numeric.TimeScale (Source TAI)

private def source (revision : String) : Source := ⟨"synthetic", revision⟩
private def event : EventId := ⟨.conjunction, "fixture"⟩

private def profile (rule : String) : Profile where
  locality := "test locality"
  rules := source rule
  coverage := ⟨0, 2, by decide, fun _ => True⟩

private def boundary (offset : ℝ) (day : DayIndex) : TAI := ⟨10 * (day : ℝ) + offset⟩

private def schedule (rule : String) (offset : ℝ) : Schedule (profile rule) where
  source := source rule
  boundary := boundary offset
  nonempty := by
    intro day _
    simp [boundary]
  ordered := by
    intro left right _ _ earlier
    have adjacent : left + 1 ≤ right := Int.add_one_le_iff.mpr earlier
    have cast : ((left + 1 : Int) : ℝ) ≤ (right : ℝ) := by exact_mod_cast adjacent
    dsimp [boundary]
    linarith

private def exactTime (instant : TAI) : Enclosure := ⟨instant, instant, le_rfl⟩

private def evidence (rule : String) (offset earliest latest : ℝ) (ordered : earliest ≤ latest) :
    Evidence event (profile rule) where
  eventTime :=
    { source := source "event time"
      validity := ⟨⟨-1⟩, ⟨30⟩, by norm_num⟩
      applicable := fun o => o.model = source "event model" ∧ earliest ≤ o.instant.seconds ∧
        o.instant.seconds ≤ latest
      time := ⟨⟨earliest⟩, ⟨latest⟩, ordered⟩
      sound := fun h _ => h.2 }
  boundaries :=
    { source := source "boundaries"
      applicable := fun s => ∀ day, s.boundary day = boundary offset day
      bound := fun day => exactTime (boundary offset day)
      sound := by
        intro s day boundariesMatch _
        rw [boundariesMatch day, boundariesMatch (day + 1)]
        exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩ }
  compatible := fun _ => True

private theorem admits {rule : String} {offset earliest latest t : ℝ}
    {ordered : earliest ≤ latest} (lo : earliest ≤ t) (hi : t ≤ latest)
    (valid : -1 ≤ t ∧ t < 30) :
    (evidence rule offset earliest latest ordered).Admits
      ⟨⟨source "event model", ⟨t⟩⟩, schedule rule offset⟩ :=
  ⟨⟨rfl, lo, hi⟩, valid, fun _ => rfl, trivial⟩

private def baseline := evidence "baseline" 0 10 10 le_rfl
private def shifted := evidence "shifted" 1 10 10 le_rfl
private def straddling := evidence "baseline" 0 9 10 (by norm_num)
private def outside := evidence "baseline" 0 20 20 le_rfl

private theorem baselineLabel : baseline.Robust 1 :=
  Evidence.robust_of_margin
    ⟨_, admits (t := 10) le_rfl le_rfl (by norm_num)⟩
    (by norm_num [baseline, evidence, boundary, exactTime, Evidence.SafeMargin,
      Coverage.Covers, profile])

private theorem shiftedLabel : shifted.Robust 0 :=
  Evidence.robust_of_margin
    ⟨_, admits (t := 10) le_rfl le_rfl (by norm_num)⟩
    (by norm_num [shifted, evidence, boundary, exactTime, Evidence.SafeMargin,
      Coverage.Covers, profile])

-- Exactly at the next start, the earlier day is excluded.
example : baseline.Possible 1 ∧ ¬ baseline.Possible 0 := by
  constructor
  · exact (Evidence.possible_iff_of_robust baselineLabel).2 rfl
  · intro assigned
    exact (by decide : (0 : DayIndex) ≠ 1) ((Evidence.possible_iff_of_robust baselineLabel).1 assigned)

example : ¬ baseline.Candidate 0 := by
  rintro ⟨_, instant, time, _, beforeNext⟩
  change 10 ≤ instant.seconds ∧ instant.seconds ≤ 10 at time
  norm_num [baseline, evidence, exactTime, boundary] at beforeNext
  exact (not_lt_of_ge time.1) beforeNext

-- The same event can fall on either side in two admitted completions.
example : straddling.Ambiguous := by
  refine ⟨0, 1, by decide, ⟨_, admits (t := 9) le_rfl (by norm_num) (by norm_num), ?_⟩,
    ⟨_, admits (t := 10) (by norm_num) le_rfl (by norm_num), ?_⟩⟩
  all_goals norm_num [Schedule.Contains, profile, Coverage.Covers, schedule, boundary]

-- An admitted event at the coverage limit has no permitted assignment.
example : outside.Consistent ∧ outside.Unsupported := by
  refine ⟨⟨_, admits (t := 20) le_rfl le_rfl (by norm_num)⟩, ?_⟩
  rintro ⟨day, completion, assigned⟩
  have eventTime : 20 ≤ completion.occurrence.instant.seconds := assigned.1.1.2.1
  have next := assigned.2.2.2
  rw [assigned.1.2.2.1 (day + 1)] at next
  have covered := assigned.2.1
  change 0 ≤ day ∧ day < 2 ∧ True at covered
  have nextDay : day + 1 ≤ 2 := Int.add_one_le_iff.mpr covered.2.1
  have cast : ((day + 1 : Int) : ℝ) ≤ 2 := by exact_mod_cast nextDay
  dsimp [boundary] at next
  linarith

-- A tighter joint condition can remove a label that survives the outer envelope.
private def beforeCrossing : Evidence event (profile "baseline") :=
  { straddling with compatible := fun c => c.occurrence.instant.seconds = 9 }

example : beforeCrossing.Candidate 1 ∧ ¬ beforeCrossing.Possible 1 := by
  constructor
  · refine ⟨?_, ⟨10⟩, ?_⟩ <;>
      norm_num [beforeCrossing, straddling, evidence, profile, Coverage.Covers,
        Enclosure.Contains, exactTime, boundary]
  · rintro ⟨completion, assigned⟩
    have time : completion.occurrence.instant.seconds = 9 := assigned.1.2.2.2
    have afterStart := assigned.2.2.1
    rw [time, assigned.1.2.2.1 1] at afterStart
    norm_num [boundary] at afterStart

-- Shifting the rule by one second changes the label by one day index.
example : baseline.Possible 1 ∧ shifted.Possible 0 ∧
    (1 : DayIndex) - 0 ≤ 1 ∧ (0 : DayIndex) - 1 ≤ 1 := by
  have left : baseline.Possible 1 := (Evidence.possible_iff_of_robust baselineLabel).2 rfl
  have right : shifted.Possible 0 := (Evidence.possible_iff_of_robust shiftedLabel).2 rfl
  have bounds (day : DayIndex) (candidate : baseline.Candidate day ∨ shifted.Candidate day) :
      0 ≤ day ∧ day ≤ 1 := by
    rcases candidate with h | h
    all_goals
      have covered : 0 ≤ day ∧ day < 2 ∧ True := h.1
      exact ⟨covered.1, Int.lt_add_one_iff.mp covered.2.1⟩
  exact ⟨left, right, Evidence.spread_of_candidate_bounds bounds left right⟩

end Silmaril.Science.Astronomy.EventDay
