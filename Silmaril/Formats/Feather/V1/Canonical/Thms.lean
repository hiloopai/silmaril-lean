module

public import Silmaril.Formats.Feather.V1.Canonical.Defs
import Silmaril.Proofs.Formats.Feather.V1.Canonical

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

end Silmaril.Formats.Feather.V1.Canonical
