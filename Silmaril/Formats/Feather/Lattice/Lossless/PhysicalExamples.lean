module

import Silmaril.Formats.Feather.Lattice.Lossless.Physical
import Silmaril.Formats.Feather.V1.Physical.Examples

/-! Kernel-checked end-to-end witness for the canonical Feather V1 physical
wire bundle. -/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.PhysicalExamples

open Silmaril
open Silmaril.Formats
open Silmaril.Formats.Feather.V1.Physical
open Silmaril.Formats.Feather.V1.Physical.Examples
open Silmaril.Formats.Feather.Lattice.Lossless

set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

/-- The checked-in mixed physical fixture has a bundled canonical-wire witness. -/
theorem fixture_bundled :
    ∃ result, physicalWireLossless.rel (kbytesOctets fixture) result := by
  obtain ⟨table, cells, wire⟩ := fixture_wire
  have canonical : KBytes.ofList fixture.toList = fixture := by decide +kernel
  refine ⟨⟨table, cells, expected⟩, ?_⟩
  simpa [physicalWireRelation, kbytesOctets, canonical] using
    (show ∃ framing : LegacyFraming fixture,
      Wire framing table cells expected from ⟨fixtureFraming, wire⟩)

end Silmaril.Formats.Feather.Lattice.Lossless.PhysicalExamples
