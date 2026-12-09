module

public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Proofs.Formats.Feather.V1.Canonical
import Silmaril.Formats.Feather.V1.Category.Thms

public section

namespace Silmaril.Formats.Feather.V1.Canonical

open Silmaril

/-- The refinement entails the existing physical relation. -/
theorem physical_of_wire {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Wire framing table cells observation) :
    Physical.Wire framing table cells observation :=
  wire.physical

/-- A successful canonical check yields the canonical relation. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List Physical.PhysicalColumn} (read : readFile framing = .ok observation) :
    ∃ table cells, Wire framing table cells observation :=
  Proofs.Formats.Feather.V1.Canonical.readFile_sound read

/-- Every canonical witness passes `paddingChecked`. So a file that fails it has
no canonical witness for that framing: this is relation-level exclusion, by
completeness of the CATEGORY metadata reader. -/
theorem paddingChecked_of_wire {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List Physical.Cells} {observation : List Physical.PhysicalColumn}
    (wire : Wire framing table cells observation) : paddingChecked framing = true :=
  Proofs.Formats.Feather.V1.Canonical.paddingChecked_of_wire wire

theorem excluded_of_paddingChecked {input : KBytes} {framing : LegacyFraming input}
    (failed : paddingChecked framing = false) (table : Table) (cells : List Physical.Cells)
    (observation : List Physical.PhysicalColumn) : ¬ Wire framing table cells observation :=
  fun wire => by rw [paddingChecked_of_wire wire] at failed; cases failed

/-- The padding check depends on the framing only through the input bytes. -/
theorem paddingChecked_framing {input : KBytes} (framing framing' : LegacyFraming input) :
    paddingChecked framing = paddingChecked framing' := by
  unfold paddingChecked
  rw [Category.readMetadata_framing framing framing']

/-- If one framing of the input fails the padding check, no framing of that
input has a canonical witness. -/
theorem excluded_input {input : KBytes} {framing : LegacyFraming input}
    (failed : paddingChecked framing = false) (framing' : LegacyFraming input) (table : Table)
    (cells : List Physical.Cells) (observation : List Physical.PhysicalColumn) :
    ¬ Wire framing' table cells observation :=
  excluded_of_paddingChecked ((paddingChecked_framing framing' framing).trans failed) table
    cells observation

end Silmaril.Formats.Feather.V1.Canonical
