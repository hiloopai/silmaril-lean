module

public import Silmaril.Formats.Feather.Lattice.Lossless.Physical
public import Silmaril.Formats.Feather.V1.Physical.Examples

/-! Kernel-checked end-to-end witness for the canonical Feather V1 physical
wire bundle. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.PhysicalExamples

open Silmaril
open Silmaril.Formats
open Silmaril.Relational
open Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical
open Silmaril.Formats.Feather.V1.Physical.Examples
open Silmaril.Formats.Feather.Lattice.Lossless

set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

/-- The checked-in mixed physical fixture has a bundled canonical-wire witness. -/
theorem fixture_bundled :
    ∃ result, physicalWireLossless.rel fixture.toList result := by
  obtain ⟨table, cells, wire⟩ := fixture_wire
  have fixture_nonempty : fixture.toList ≠ [] := by decide +kernel
  have fixture_length : fixture.toList.length ≤ KBytes.defaultChunkSize := by decide +kernel
  have canonical : KBytes.ofList fixture.toList = fixture := by
    rw [KBytes.ofList_le_defaultChunkSize fixture_nonempty fixture_length]
    unfold fixture
    congr 1
  refine ⟨⟨table, cells, expected⟩, ?_⟩
  let targetFraming : LegacyFraming (KBytes.ofList fixture.toList) :=
    canonical.symm ▸ fixtureFraming
  have targetWire : Wire targetFraming table cells expected := by
    simpa [targetFraming] using (physicalWire_cast canonical.symm wire)
  have sourceEq : KBytes.ofList fixture.toList =
      KBytes.ofList (Bytes.ofList fixture.toList).toList :=
    (congrArg KBytes.ofList (Silmaril.Formats.Bytes.toList_ofList fixture.toList)).symm
  let framing : LegacyFraming (KBytes.ofList (Bytes.ofList fixture.toList).toList) :=
    sourceEq ▸ targetFraming
  exact ⟨framing, by simpa [framing] using (physicalWire_cast sourceEq targetWire)⟩

end Silmaril.Formats.Feather.Lattice.Lossless.PhysicalExamples
