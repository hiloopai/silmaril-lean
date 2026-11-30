module

public import Silmaril.Science.Astronomy.Noon.Civil.Coverage.Defs
public import Silmaril.Numeric.TimeZone.Policy.Defs
import Silmaril.Numeric.TimeZone.Policy.Thms

namespace Silmaril.Proofs.Science.Astronomy.Noon.Coverage

open Silmaril.Science.Astronomy.Noon.Civil
open Silmaril.Numeric TimeZone

private theorem wall_denote (wall : WallTime) : wall.denote = wall :=
  congrArg Timestamp.Ticks.mk (Int.mul_one _)

public theorem referenceCandidates_complete {zone : NamedZone} {reference : Rules} {wall : WallTime}
    {lower upper : Int} (agreement : AgreesOnSupport zone reference)
    (bounded : reference.OffsetsWithin lower upper) (covers : CoversCandidateWindow zone wall lower upper) :
    (referenceCandidates zone reference wall).Complete := by
  intro instant
  rw [NamedZone.resolveLocal_candidates, wall_denote, Rules.mem_candidates_iff]
  constructor
  · intro h
    have forward : zone.rules.toLocal? instant = some wall := h
    have supported := Rules.toLocal_isSome_iff.mp (show (zone.rules.toLocal? instant).isSome = true by simp [forward])
    simpa [Rules.Matches, Rules.toLocal?, ← agreement instant supported] using forward
  · intro h
    have forward : reference.toLocal? instant = some wall := h
    cases found : reference.offsetAt? instant with
    | none => simp [Rules.toLocal?, found] at forward
    | some offset =>
      have localReading : offset.toLocal instant = wall := by simpa [Rules.toLocal?, found] using forward
      have ticks : instant.ticks + offset.nanoseconds = wall.ticks := congrArg (·.ticks) localReading
      have ⟨hlo, hhi⟩ := Rules.offsetAt_bounds bounded found
      have ⟨startCovered, stopCovered⟩ := covers
      have supported : zone.rules.Supports instant := by
        change zone.start.denote.ticks ≤ instant.ticks ∧ instant.ticks < zone.stop.denote.ticks
        exact ⟨by omega, by omega⟩
      change zone.rules.toLocal? instant = some wall
      rw [Rules.toLocal?, agreement instant supported, found, Option.map_some, localReading]

public theorem mem_policyCandidates_iff (schedule : PolicySchedule) (wall : WallTime) (instant : UnixTime) :
    instant ∈ (schedule.namedZone.resolveLocal wall).candidates ↔
      ∃ policy, schedule.policyAt? instant = some policy ∧
        (Offset.ofSeconds policy.totalSeconds).toLocal instant = wall := by
  rw [NamedZone.resolveLocal_candidates, wall_denote, Rules.mem_candidates_iff, Rules.Matches, Rules.toLocal?,
    ← schedule.policyAt_map]
  cases schedule.policyAt? instant <;> simp

public theorem policyCandidate_offset_bounds {schedule : PolicySchedule} {wall : WallTime}
    {instant : UnixTime} {lower upper : Int} (bounded : schedule.namedZone.rules.OffsetsWithin lower upper)
    (member : instant ∈ (schedule.namedZone.resolveLocal wall).candidates) :
    lower ≤ wall.ticks - instant.ticks ∧ wall.ticks - instant.ticks ≤ upper := by
  obtain ⟨policy, hpolicy, hlocal⟩ := (mem_policyCandidates_iff schedule wall instant).mp member
  have lookup : schedule.namedZone.rules.offsetAt? instant = some (Offset.ofSeconds policy.totalSeconds) := by
    rw [← schedule.policyAt_map, hpolicy, Option.map_some]
  have ticks := congrArg (·.ticks) hlocal
  change instant.ticks + (Offset.ofSeconds policy.totalSeconds).nanoseconds = wall.ticks at ticks
  have ⟨hlo, hhi⟩ := Rules.offsetAt_bounds bounded lookup
  exact ⟨by omega, by omega⟩

end Silmaril.Proofs.Science.Astronomy.Noon.Coverage
