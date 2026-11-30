module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer

/-- The public reader recovers the schema, bases in the supplied order,
original physical columns, and reference typed batches through exact EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ bases batches, bases.Perm input.bases ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map originalPhysical) =
        input.records.map (List.map (Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical)) ∧
      Utf8.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer
