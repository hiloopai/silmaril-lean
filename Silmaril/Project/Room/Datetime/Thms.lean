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

end Silmaril.Project.Room.Datetime
