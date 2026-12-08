module

public import Silmaril.Formats.Feather.V2.Lz4.Passthrough
import Silmaril.Proofs.Formats.Feather.V2.Lz4Passthrough

public section

/-! The arrow-rs passthrough fixture under the BUFFER/LZ4_FRAME point. All
statements here are kernel theorems. `scripts/feather-v2-oracle/passthrough.py`
is the independent PyArrow check of the same bytes. -/

namespace Silmaril.Formats.Feather.V2.Lz4.Passthrough.Examples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Lz4.Passthrough

/-- The fixture is in the BUFFER/LZ4_FRAME whole-file relation with the exact
expected ordered fields, batch and cells. -/
theorem feather_rel : Rel {} feather expected :=
  Proofs.Formats.Feather.V2.Lz4Passthrough.rel

/-- Every whole-file witness indexes exactly one block, `block`, with the
expected fields. -/
theorem witness_block {table : AbstractTable} (wire : WholeWire {} feather table) :
    wire.footer.blocks = [block] ∧ wire.footer.fields = fields :=
  Proofs.Formats.Feather.V2.Lz4Passthrough.outer wire

/-- In every record witness for that block, descriptors 0–3 take the `-1`
passthrough branch and descriptor 4 the compressed branch, declaring 122
bytes. -/
theorem witness_prefixes {rows : List Row} (wire : RecordWire {} feather fields block rows) :
    wire.buffers.map (·.plan.lengthPrefix) = prefixes :=
  Proofs.Formats.Feather.V2.Lz4Passthrough.record_prefixes wire

/-- Every whole-file witness's record takes those branches. -/
theorem every_witness {table : AbstractTable} (wire : WholeWire {} feather table) :
    ∃ rows, ∃ record : RecordWire {} feather fields block rows,
      record.buffers.map (·.plan.lengthPrefix) = prefixes := by
  have ⟨hBlocks, hFields⟩ := witness_block wire
  have records := wire.records
  rw [hBlocks, hFields] at records
  generalize table.batches = batches at records
  cases records with
  | cons first _ =>
    obtain ⟨record⟩ := first
    exact ⟨_, record, witness_prefixes record⟩

end Silmaril.Formats.Feather.V2.Lz4.Passthrough.Examples
