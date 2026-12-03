module

public import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Arrow.FileReader.Thms

@[expose] public section

namespace Silmaril.Formats.Feather.V2

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

theorem WholeWire.footer_blocks_order {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    List.Pairwise (fun earlier later : FileBlock => earlier.endOffset ≤ later.offset)
      wire.footer.blocks :=
  wire.footerBlocks.block_order

theorem WholeWire.block_ranges {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table)
    {block : FileBlock} (member : block ∈ wire.footer.blocks) :
    16 + wire.schema.size ≤ block.offset ∧ block.offset % 8 = 0 ∧
      8 ≤ block.metadataLength ∧ block.metadataLength % 8 = 0 ∧
      block.bodyLength % 8 = 0 ∧ block.endOffset ≤ wire.span.start :=
  wire.footerBlocks.block_range member

theorem WholeWire.schema_is_embedded {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    wire.schema.fields = wire.footer.fields := by
  exact wire.schemaMatches.symm

/- A checked `WholeWire` is the public witness producer boundary. -/
theorem rel_of_checked_wire {limits : ObservationLimits} {input : KBytes}
    {table : AbstractTable} (wire : WholeWire limits input table) :
    Rel limits input table :=
  Rel.intro wire

end Silmaril.Formats.Feather.V2
