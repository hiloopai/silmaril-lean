module

public import Silmaril.Logic.Datetime.Thms
public import Silmaril.Project.Room.Datetime.Defs
import Silmaril.Numeric.TimeZone.Named.Thms
import Silmaril.Numeric.TimeZone.Thms
-- Expose the standard calendar definitions to kernel reduction for the two dates.
import all Std.Time.Date.Unit.Year
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

public section

namespace Silmaril.Proofs.Project.Room.Datetime

open Silmaril.Logic.Datetime Silmaril.Numeric.TimeZone Silmaril.Project.Room.Datetime

theorem fixed_candidates (offset : Offset) (wall : WallTime) :
    (rulesSemantics (.fixed offset)).candidates wall = {offset.fromLocal wall} := by
  ext instant
  change (Rules.fixed offset).Matches wall instant ↔ instant ∈ ({offset.fromLocal wall} : Set UnixTime)
  rw [← Rules.mem_candidates_iff]
  simp [Rules.candidates]

theorem newYork_fold :
    (newYorkModel.zone rfl newYorkRef).candidates foldWall = {firstInstant, secondInstant} := by
  have resolved : Iana2025b.newYork2025.resolveLocal foldWall =
      .ambiguous firstInstant secondInstant [] := by decide +kernel
  have candidates : Iana2025b.newYork2025.rules.candidates foldWall =
      (Iana2025b.newYork2025.resolveLocal foldWall).candidates :=
    (NamedZone.resolveLocal_candidates Iana2025b.newYork2025 foldWall).symm
  ext instant
  change Iana2025b.newYork2025.rules.Matches foldWall instant ↔
    instant ∈ ({firstInstant, secondInstant} : Set UnixTime)
  rw [← Rules.mem_candidates_iff, candidates, resolved]
  simp [LocalResolution.candidates, Set.mem_insert_iff]

theorem fixedOffset_satisfies : newYorkRoom.Sat (CategoryTheory.Discrete.mk fixedOffsetModel)
    uniqueAtFold := by
  change (rulesSemantics (.fixed (Offset.ofSeconds (-14400)))).MustResolve foldWall {firstInstant}
  rw [ZoneSemantics.mustResolve_singleton_iff, fixed_candidates]
  rfl

theorem newYork_refutes : ¬ newYorkRoom.Sat (CategoryTheory.Discrete.mk newYorkModel)
    uniqueAtFold := by
  change ¬ (newYorkModel.zone rfl newYorkRef).MustResolve foldWall {firstInstant}
  intro h
  have secondMem : secondInstant ∈ (newYorkModel.zone rfl newYorkRef).candidates foldWall := by
    rw [newYork_fold]
    simp
  have equal : secondInstant = firstInstant := h.2 secondMem
  exact (by decide +kernel : secondInstant ≠ firstInstant) equal

theorem midnightSpacing_iff {S : Signature} (model : Model S UnixTime WallTime Offset)
    (enabled : S.ZoneEnabled) (zone : ZoneRef S Offset) (day : Int) :
    ((setInstitution UnixTime WallTime Offset).obj S).Sat (CategoryTheory.Discrete.mk model)
      (midnightSpacing enabled zone day) ↔
    ∀ first next : UnixTime,
      first ∈ (model.zone enabled zone).candidates (localMidnight day) →
      next ∈ (model.zone enabled zone).candidates (localMidnight (day + 1)) →
      next.ticks - first.ticks = nanosecondsPerDay := by
  constructor
  · intro satisfies first next firstMem nextMem
    by_contra different
    exact satisfies _ ⟨first, next, different, rfl⟩ ⟨firstMem, nextMem⟩
  · intro spacing sentence member
    obtain ⟨first, next, different, rfl⟩ := member
    intro pair
    exact different (spacing first next pair.1 pair.2)

theorem fixedOffset_midnightSpacing (day : Int) :
    ((setInstitution UnixTime WallTime Offset).obj newYorkSignature).Sat
      (CategoryTheory.Discrete.mk fixedOffsetModel) (midnightSpacing rfl newYorkRef day) := by
  apply (midnightSpacing_iff fixedOffsetModel rfl newYorkRef day).mpr
  intro first next firstMem nextMem
  let offset := Offset.ofSeconds (-14400)
  change first ∈ (rulesSemantics (.fixed offset)).candidates (localMidnight day) at firstMem
  change next ∈ (rulesSemantics (.fixed offset)).candidates (localMidnight (day + 1)) at nextMem
  rw [fixed_candidates, Set.mem_singleton_iff] at firstMem nextMem
  subst first next
  change (day + 1) * nanosecondsPerDay - offset.nanoseconds -
    (day * nanosecondsPerDay - offset.nanoseconds) = nanosecondsPerDay
  rw [Int.add_mul, Int.one_mul]
  omega

theorem springMidnight_dates :
    (⟨⟨2025, 3, 9⟩, 0⟩ : CivilReading).toWall? = some (localMidnight springDay) ∧
    (⟨⟨2025, 3, 10⟩, 0⟩ : CivilReading).toWall? = some (localMidnight (springDay + 1)) :=
  by decide +kernel

private theorem newYork_candidates_singleton (wall : WallTime) (instant : UnixTime)
    (listed : Iana2025b.newYork2025.rules.candidates wall = [instant]) :
    (newYorkModel.zone rfl newYorkRef).candidates wall = {instant} := by
  ext candidate
  change Iana2025b.newYork2025.rules.Matches wall candidate ↔ candidate ∈ ({instant} : Set UnixTime)
  rw [← Rules.mem_candidates_iff, listed]
  simp

theorem newYork_springMidnight_candidates :
    (newYorkModel.zone rfl newYorkRef).candidates (localMidnight springDay) = {springFirstInstant} ∧
    (newYorkModel.zone rfl newYorkRef).candidates (localMidnight (springDay + 1)) = {springNextInstant} :=
  ⟨newYork_candidates_singleton _ _ (by decide +kernel),
    newYork_candidates_singleton _ _ (by decide +kernel)⟩

theorem springMidnight_spacing :
    springNextInstant.ticks - springFirstInstant.ticks =
      (23 * 3600) * Numeric.Timestamp.TickUnit.second.nanosecondsPerTick := by decide +kernel

theorem newYork_refutes_midnightSpacing :
    ¬ ((setInstitution UnixTime WallTime Offset).obj newYorkSignature).Sat
      (CategoryTheory.Discrete.mk newYorkModel) (midnightSpacing rfl newYorkRef springDay) := by
  intro satisfies
  have firstMem : springFirstInstant ∈
      (newYorkModel.zone rfl newYorkRef).candidates (localMidnight springDay) := by
    rw [newYork_springMidnight_candidates.1]
    rfl
  have nextMem : springNextInstant ∈
      (newYorkModel.zone rfl newYorkRef).candidates (localMidnight (springDay + 1)) := by
    rw [newYork_springMidnight_candidates.2]
    rfl
  have fullDay := (midnightSpacing_iff newYorkModel rfl newYorkRef springDay).mp
    satisfies springFirstInstant springNextInstant firstMem nextMem
  rw [springMidnight_spacing] at fullDay
  exact (by decide +kernel :
    (23 * 3600) * Numeric.Timestamp.TickUnit.second.nanosecondsPerTick ≠ nanosecondsPerDay) fullDay

end Silmaril.Proofs.Project.Room.Datetime
