module

public import Silmaril.Formats.Feather.Lattice.Lossless.Defs
public import Silmaril.Formats.Feather.V1.Physical.Thms
public import Silmaril.Prelude.Bytes.Literal.Thms

/-! A canonical-byte Feather V1 physical wire profile.

The carrier deliberately keeps the logical metadata table, physical cells and
physical columns together. The relation uses the canonical `KBytes.ofList`
representation for each shared byte string. This avoids treating distinct raw
KBytes trees as structurally equal while retaining an independent `Physical.Wire`
judgment underneath.
-/

@[expose] public section

namespace Silmaril.Formats.Feather.Lattice.Lossless

open Silmaril
open Silmaril.Relational
open Silmaril.Formats
open Silmaril.Formats.Compression

structure PhysicalResult where
  table : V1.Table
  cells : List V1.Physical.Cells
  observation : List V1.Physical.PhysicalColumn
  deriving DecidableEq

/-- The independent Feather V1 physical wire relation on canonical KBytes. -/
def physicalWireRelation : FormatRelation PhysicalResult :=
  fun bytes result =>
    ∃ framing : V1.LegacyFraming (KBytes.ofList bytes.toList),
      V1.Physical.Wire framing result.table result.cells result.observation

/-- Same shared bytes and two physical wire witnesses determine the complete
logical/physical result. -/
theorem physicalWireRelation_lawful : FormatRelation.Lawful physicalWireRelation := by
  intro bytes result result' left right
  rcases left with ⟨framing, wire⟩
  rcases right with ⟨framing', wire'⟩
  rcases V1.Physical.Wire.unique_input wire wire' with ⟨table, cells, observation⟩
  cases result
  cases result'
  simp_all

/-- The canonical physical wire profile as the public lawful bundle. -/
def physicalWireLossless : Lossless PhysicalResult :=
  FormatRelation.toLossless physicalWireRelation physicalWireRelation_lawful

/-- Transport a physical wire witness across an explicit KBytes equality. -/
theorem physicalWire_cast {input input' : KBytes} (equal : input = input')
    {framing : V1.LegacyFraming input} {table : V1.Table}
    {cells : List V1.Physical.Cells} {observation : List V1.Physical.PhysicalColumn}
    (wire : V1.Physical.Wire framing table cells observation) :
    V1.Physical.Wire (equal ▸ framing) table cells observation := by
  cases equal
  exact wire

/-- Every bundled result still exposes the independent physical wire witness. -/
theorem physicalWireLossless_spec {stored : List UInt8} {result : PhysicalResult}
    (valid : physicalWireLossless.rel stored result) :
    ∃ framing : V1.LegacyFraming (KBytes.ofList stored),
      V1.Physical.Wire framing result.table result.cells result.observation := by
  have valid' : ∃ framing : V1.LegacyFraming (KBytes.ofList (Bytes.ofList stored).toList),
      V1.Physical.Wire framing result.table result.cells result.observation := by
    simpa [physicalWireLossless, FormatRelation.toLossless, physicalWireRelation] using valid
  rcases valid' with ⟨framing, wire⟩
  have canonical : KBytes.ofList (Bytes.ofList stored).toList = KBytes.ofList stored :=
    congrArg KBytes.ofList (Silmaril.Formats.Bytes.toList_ofList stored)
  let targetFraming : V1.LegacyFraming (KBytes.ofList stored) := canonical ▸ framing
  exact ⟨targetFraming, physicalWire_cast canonical wire⟩

end Silmaril.Formats.Feather.Lattice.Lossless
