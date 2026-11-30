module

public import Silmaril.Project.Room.Datetime.Defs
import Silmaril.Logic.Datetime.Thms
import Silmaril.Numeric.TimeZone.Named.Thms
import Silmaril.Numeric.TimeZone.Thms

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

end Silmaril.Proofs.Project.Room.Datetime
