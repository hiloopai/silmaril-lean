module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer

theorem Internal.checked_order {α : Type} {ids : List Int} {bases ordered : List (Int × α)}
    (checked : Internal.orderBases ids bases = some ordered) :
    ordered.Perm bases ∧ ordered.map Prod.fst = ids :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.checked_order checked

theorem Internal.expand_indices {bindings : Many.Internal.Bindings} {ordinal : Nat}
    {indices : RecordIndices} {batch : Batch}
    (expanded : Internal.expandBatch ordinal bindings indices = .ok batch) :
    batch.map (·.indices) = indices :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.expand_indices expanded

theorem Internal.records_reference {columns : List (Field × DictionaryValues)}
    {ordinal : Nat} {records : List RecordIndices} {batches : List Batch}
    (expanded : Internal.expandRecords (columns.map fun (field, base) => (field, base.toArray))
      ordinal records = .ok batches) :
    records.mapM (referenceBatch (columns.map Prod.snd)) = some batches :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.records_reference expanded

/-- The public reader recovers the caller's schema, every base in the
requested frame order, each ordered typed batch, and exact EOS. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ ordered batches, ordered.Perm input.bases ∧ ordered.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      Many.read limits wire = .ok ⟨input.fields, ordered, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.emit_roundtrip written

/-- Two successful base orders preserve every lookup by ID and every typed
batch in schema order. -/
theorem emit_base_order {limits : Limits} {input : Input} {order : List Int}
    {firstWire secondWire : KBytes} (first : emit limits input = .ok firstWire)
    (second : emit limits { input with baseOrder := order } = .ok secondWire) :
    ∃ firstBases secondBases batches,
      Many.read limits firstWire = .ok ⟨input.fields, firstBases, batches, .eos (firstWire.len - 8)⟩ ∧
      Many.read limits secondWire = .ok ⟨input.fields, secondBases, batches, .eos (secondWire.len - 8)⟩ ∧
      ∀ id, firstBases.lookup id = secondBases.lookup id :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Writer.emit_base_order first second

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer
