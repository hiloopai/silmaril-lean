module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement

open Silmaril.Formats
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (Batch TypedColumn rowWork bufferIndex)
open Stream.Mixed.Values.Replacement (Event Generations replay initial)
open Stream.Mixed.Values.Compressed.Internal (layoutFields)
open Stream.Mixed.Values.Zstd (BodyWire)
open Stream.Mixed.Values.Zstd.Replacement (Limits Trace TraceWire)
open Stream.Many.Internal (forWidth recordFrameWork)
open Stream.Mixed.Signed (IndexCellWireWith)

theorem record_slot_using {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations} {batch : Batch}
    (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Arrow.Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (selected : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ state size message logical charge bitmap data cells output,
        Stream.MessageWireUsing readZstdBatchMessage (forWidth limits.zstd.typed trace.fields.length)
          input state.cursor.offset size message ∧ message.kind = .record ∧
        BodyWire limits.zstd input (layoutFields trace.fields) state
          (recordFrameWork trace.fields.length + rowWork trace.fields * message.metadata.rowCount)
          size message logical charge ∧
        (logical.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧
        IndexCellWireWith index.signed index.width bitmap.bytes data.bytes row slot ∧
        values.cells[row]? = some output ∧ Stream.Mixed.Signed.referenceCell cells slot = some output := by
  obtain ⟨tags, state, size, message, logical, bitmap, data, cells, output, frame, kind,
    ⟨charge, body⟩, selectedBuffers, active, original, expanded, reference⟩ :=
    Stream.Mixed.Values.Compressed.Replacement.record_slot
      (profile := Stream.Mixed.Values.Zstd.Replacement.Internal.profile limits) wire events fieldAt columnAt selected
  exact ⟨tags, state, size, message, logical, charge, bitmap, data, cells, output,
    frame, kind, body, selectedBuffers, active, original, expanded, reference⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement
