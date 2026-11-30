module

public import Silmaril.Formats.TZif.Database.Defs

public section

namespace Silmaril.Proofs.Formats.TZif.Database

open Silmaril.Formats.TZif Silmaril.Numeric.Timestamp Silmaril.Numeric.TimeZone

theorem namedZone_schedule {block : Block} {name : String} {start stop : Ticks .utcInstant .second}
    {zone : NamedZone} (built : block.toNamedZone? name start stop = some zone) :
    ∃ schedule, block.toSchedule? start stop = some schedule ∧ zone.rules = .scheduled schedule := by
  cases selected : block.explicitRows? start.ticks stop.ticks with
  | none => simp [Block.toNamedZone?, selected] at built
  | some result =>
    obtain ⟨initial, rows⟩ := result
    simp only [Block.toNamedZone?, Block.toSchedule?, selected, bind, Option.bind] at built ⊢
    have mapped : (rows.map fun row => (⟨⟨row.second⟩, row.localType.offsetSeconds⟩ :
        SecondTransition)).map SecondTransition.toTransition = rows.map TransitionEntry.toTransition := by
      rw [List.map_map]
      rfl
    unfold NamedZone.ofTransitions? at built
    split at built
    · rename_i ordered
      cases built
      refine ⟨_, ?_, rfl⟩
      rw [← mapped]
      simp only [Schedule.ofTransitions?, dite_eq_left ordered]
    · contradiction

end Silmaril.Proofs.Formats.TZif.Database
