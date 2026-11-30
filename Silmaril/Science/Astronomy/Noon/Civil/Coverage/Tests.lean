module

import Silmaril.Science.Astronomy.Noon.Civil.Coverage.Thms
-- Expose the standard calendar definitions to kernel reduction in these fixtures.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

namespace Silmaril.Science.Astronomy.Noon.Civil.Tests

open Silmaril.Numeric TimeZone

private def date : Gregorian.CivilDate := ⟨1970, 1, 1⟩
private def wall : WallTime := ⟨43200000000000⟩
private def standard : OffsetPolicy := ⟨3600, 0⟩
private def reduced : OffsetPolicy := ⟨3600, -1800⟩

-- The cut is at 11:15 nominal Unix time. Signed saving changes the total by 30 minutes.
private def halfHour (before after : OffsetPolicy) : PolicySchedule :=
  ⟨"Example/HalfHour", ⟨0⟩, ⟨86400⟩, before, [⟨⟨40500⟩, after⟩], by
    change (0 : Int) < 40500000000000 ∧ (40500000000000 : Int) < 86400000000000
    decide⟩

private def fold := halfHour standard reduced
private def gap := halfHour reduced standard
private def first : UnixTime := ⟨39600000000000⟩
private def second : UnixTime := ⟨41400000000000⟩

example : resolveNoon? fold.namedZone date = some (wall, .ambiguous first second []) := by
  decide +kernel

example : fold.policyAt? second = some ⟨3600, -1800⟩ := by decide +kernel

private theorem gap_bound : gap.namedZone.rules.OffsetsWithin 1800000000000 3600000000000 := by
  intro segment member
  change segment ∈ ([⟨⟨0⟩, ⟨40500000000000⟩, ⟨1800000000000⟩⟩,
    ⟨⟨40500000000000⟩, ⟨86400000000000⟩, ⟨3600000000000⟩⟩] : List Segment) at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

example : (referenceCandidates gap.namedZone gap.namedZone.rules wall).IsGap := by
  have covered : CoversCandidateWindow gap.namedZone wall 1800000000000 3600000000000 := by
    unfold CoversCandidateWindow
    decide +kernel
  exact referenceCandidates_gap_of_noSolution
    (referenceCandidates_complete (fun _ _ => rfl) gap_bound covered) (by decide +kernel)

-- The only preimage under the fixed reference is exactly at the exclusive stop.
private def stopAtNoon : NamedZone := ⟨"Example/Stop", ⟨0⟩, ⟨43200⟩, 0, [], by decide⟩
private def fixed : Rules := .fixed (Offset.ofSeconds 0)

example : resolveNoon? stopAtNoon date = some (wall, .noSolution) := by decide +kernel

example : ¬ (referenceCandidates stopAtNoon fixed wall).Complete := by
  intro complete
  let instant : UnixTime := ⟨43200000000000⟩
  have matchesReference : fixed.Matches wall instant := by
    unfold Rules.Matches
    decide +kernel
  have covered := (complete instant).mpr matchesReference
  have empty : stopAtNoon.resolveLocal wall = .noSolution := by decide +kernel
  simp [empty, LocalResolution.candidates] at covered

end Silmaril.Science.Astronomy.Noon.Civil.Tests
