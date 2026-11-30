module

public import Silmaril.Project.Room.Datetime.Defs
public import Silmaril.Logic.Datetime.Thms
public import Silmaril.Numeric.TimeZone.Thms
import Silmaril.Proofs.Project.Room.Datetime

public section

namespace Silmaril.Project.Room.Datetime

open Silmaril.Logic.Datetime Silmaril.Numeric.TimeZone

/-- The forward function is defined at every covered instant and only there. -/
theorem rules_localAt_isSome_iff (rules : Rules) (instant : UnixTime) :
    ((rulesSemantics rules).localAt instant).isSome = true ↔
      instant ∈ (rulesSemantics rules).instantCovered :=
  Rules.toLocal_isSome_iff

/-- The rule's executable list enumerates exactly the room's observed inverse fiber. -/
theorem mem_rules_candidates_iff (rules : Rules) (wall : WallTime) (instant : UnixTime) :
    instant ∈ rules.candidates wall ↔ instant ∈ (rulesSemantics rules).candidates wall :=
  Rules.mem_candidates_iff

/-- The complete inverse of a total fixed offset is the indicated singleton at every wall tick. -/
theorem fixed_complete (offset : Offset) (wall : WallTime) :
    wall ∈ (rulesSemantics (.fixed offset)).localComplete ∧
      (rulesSemantics (.fixed offset)).candidates wall = {offset.fromLocal wall} :=
  ⟨trivial, Proofs.Project.Room.Datetime.fixed_candidates offset wall⟩

/-- The named model's support is the half-open 2025 horizon in nominal Unix nanoseconds. -/
theorem newYork_support (instant : UnixTime) :
    instant ∈ (newYorkModel.zone rfl newYorkRef).instantCovered ↔
      1735689600000000000 ≤ instant.ticks ∧ instant.ticks < 1767225600000000000 :=
  Iff.rfl

/-- The named interpretation has exactly the two listed preimages within its support. -/
theorem newYork_fold :
    (newYorkModel.zone rfl newYorkRef).candidates foldWall = {firstInstant, secondInstant} :=
  Proofs.Project.Room.Datetime.newYork_fold

theorem fixedOffset_satisfies :
    newYorkRoom.Sat (CategoryTheory.Discrete.mk fixedOffsetModel) uniqueAtFold :=
  Proofs.Project.Room.Datetime.fixedOffset_satisfies

theorem newYork_refutes :
    ¬ newYorkRoom.Sat (CategoryTheory.Discrete.mk newYorkModel) uniqueAtFold :=
  Proofs.Project.Room.Datetime.newYork_refutes

/-- Satisfaction is equivalent to 24-hour spacing for every observed candidate pair. -/
theorem midnightSpacing_iff {S : Signature} (model : Model S UnixTime WallTime Offset)
    (enabled : S.ZoneEnabled) (zone : ZoneRef S Offset) (day : Int) :
    ((setInstitution UnixTime WallTime Offset).obj S).Sat (CategoryTheory.Discrete.mk model)
      (midnightSpacing enabled zone day) ↔
    ∀ first next : UnixTime,
      first ∈ (model.zone enabled zone).candidates (localMidnight day) →
      next ∈ (model.zone enabled zone).candidates (localMidnight (day + 1)) →
      next.ticks - first.ticks = nanosecondsPerDay :=
  Proofs.Project.Room.Datetime.midnightSpacing_iff model enabled zone day

/-- The fixed-offset interpretation satisfies the family for every selected day. -/
theorem fixedOffset_midnightSpacing (day : Int) :
    ((setInstitution UnixTime WallTime Offset).obj newYorkSignature).Sat
      (CategoryTheory.Discrete.mk fixedOffsetModel) (midnightSpacing rfl newYorkRef day) :=
  Proofs.Project.Room.Datetime.fixedOffset_midnightSpacing day

/-- The selected wall coordinates denote the two Gregorian midnights. -/
theorem springMidnight_dates :
    (⟨⟨2025, 3, 9⟩, 0⟩ : CivilReading).toWall? = some (localMidnight springDay) ∧
    (⟨⟨2025, 3, 10⟩, 0⟩ : CivilReading).toWall? = some (localMidnight (springDay + 1)) :=
  Proofs.Project.Room.Datetime.springMidnight_dates

/-- Both midnights are representable, with the given singletons within the named horizon. -/
theorem newYork_springMidnight_candidates :
    (newYorkModel.zone rfl newYorkRef).candidates (localMidnight springDay) = {springFirstInstant} ∧
    (newYorkModel.zone rfl newYorkRef).candidates (localMidnight (springDay + 1)) = {springNextInstant} :=
  Proofs.Project.Room.Datetime.newYork_springMidnight_candidates

/-- The interval on the nominal Unix axis spans 23 hours. -/
theorem springMidnight_spacing :
    springNextInstant.ticks - springFirstInstant.ticks =
      (23 * 3600) * Numeric.Timestamp.TickUnit.second.nanosecondsPerTick :=
  Proofs.Project.Room.Datetime.springMidnight_spacing

/-- The bounded New York interpretation refutes the 24-hour sentence family on the spring day. -/
theorem newYork_refutes_midnightSpacing :
    ¬ ((setInstitution UnixTime WallTime Offset).obj newYorkSignature).Sat
      (CategoryTheory.Discrete.mk newYorkModel) (midnightSpacing rfl newYorkRef springDay) :=
  Proofs.Project.Room.Datetime.newYork_refutes_midnightSpacing

end Silmaril.Project.Room.Datetime
