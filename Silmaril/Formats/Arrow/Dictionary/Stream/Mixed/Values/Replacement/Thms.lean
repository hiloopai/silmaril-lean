module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Readback
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement

open Many.Internal (forWidth)

/-- The trace keeps every completed frame through exact EOS or the first refusal. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : Mixed.Values.Replacement.read limits input = .ok trace) : TraceWire limits input trace :=
  Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.read_wire success

/-- Only the named ID receives new slots or a new generation. -/
theorem advance_lookup (snapshot : Snapshot) (id query : Int) (update : Update) (values : TypedColumn) :
    (snapshot.advance id update values).bases.lookup query =
      (if query = id then (snapshot.bases.lookup id).map
        (fun base => { base with cells := update.values base.cells values.cells })
       else snapshot.bases.lookup query) ∧
    (snapshot.advance id update values).generations.lookup query =
      (if query = id then (snapshot.generations.lookup id).map update.generation
       else snapshot.generations.lookup query) :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.advance_lookup snapshot id query update values

/-- A record uses the snapshot obtained by replaying its preceding events. -/
theorem TraceWire.record_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations}
    {batch : Batch} (events : trace.events = earlier ++ .record generations batch :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ offset size message,
        MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
        RecordWire input (offset + 8 + size) trace.fields snapshot.bases message batch :=
  Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.record_at wire events

/-- Every update retains its original frame, schema type and feature gate. -/
theorem TraceWire.update_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {id : Int} {update : Update}
    {values : TypedColumn} (events : trace.events = earlier ++ .dictionary id update values :: later) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    ∃ offset size message active delta,
      snapshot.bases.lookup id = some active ∧ values.kind = active.kind ∧
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧
      message.kind = .dictionary id delta ∧ Stream.Replacement.Update.ofDelta delta = update ∧
      (update = .replace → trace.advertised = true ∧ snapshot.generation id < limits.generations) ∧
      Stream.ColumnWire input (offset + 8 + size) message (baseField values.kind) values.cells :=
  Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.update_at wire events

/-- A slot uses its original validity, width and active dictionary at that record. -/
theorem TraceWire.dictionary_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {generations : Generations}
    {batch : Batch} (events : trace.events = earlier ++ .record generations batch :: later)
    {position row : Nat} {field : Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : Mixed.Signed.Indices} {values : TypedColumn} {slot : Option Int}
    (fieldAt : trace.fields[position]? = some (.dictionary field kind index))
    (columnAt : batch[position]? = some (.dictionary indices values)) (slotAt : indices[row]? = some slot) :
    let snapshot := replay (initial trace.fields trace.bases) earlier
    generations = snapshot.generations ∧
      ∃ offset size message body bitmap data cells,
        MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧
        body.toList = (input.toList.drop (offset + 8 + size)).take message.bodyLength ∧
        (message.metadata.buffers.drop (bufferIndex trace.fields position)).take 2 = [bitmap, data] ∧
        Mixed.Signed.IndexCellWireWith index.signed index.width (Body.sliceBuffer body bitmap)
          (Body.sliceBuffer body data) row slot ∧
        snapshot.bases.lookup field.id = some ⟨kind, cells⟩ ∧ values.kind = kind ∧
        Mixed.Signed.referenceExpand cells indices = some values.cells :=
  Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.dictionary_at wire events fieldAt columnAt slotAt

/-- For the same prefix and original indices, later events leave the earlier
record generation tags and dictionary observations unchanged. -/
theorem TraceWire.dictionary_stable {limits : Limits} {input other : KBytes} {first second : Trace}
    (before : TraceWire limits input first) (after : TraceWire limits other second)
    {earlier leftSuffix rightSuffix : List Event} {leftGen rightGen : Generations} {left right : Batch}
    (leftRecord : first.events = earlier ++ .record leftGen left :: leftSuffix)
    (rightRecord : second.events = earlier ++ .record rightGen right :: rightSuffix)
    (fields : first.fields = second.fields) (bases : first.bases = second.bases)
    {position : Nat} {field : Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : Mixed.Signed.Indices} {leftValues rightValues : TypedColumn}
    (fieldAt : first.fields[position]? = some (.dictionary field kind index))
    (leftColumn : left[position]? = some (.dictionary indices leftValues))
    (rightColumn : right[position]? = some (.dictionary indices rightValues)) :
    leftGen = rightGen ∧ leftValues = rightValues :=
  Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.dictionary_stable before after leftRecord rightRecord fields bases fieldAt leftColumn rightColumn


theorem replace_other (snapshot : Snapshot) {id query : Int} (different : query ≠ id)
    (values : TypedColumn) :
    (snapshot.advance id .replace values).bases.lookup query = snapshot.bases.lookup query ∧
    (snapshot.advance id .replace values).generations.lookup query = snapshot.generations.lookup query := by
  simpa [different] using advance_lookup snapshot id query .replace values

/-- The two null routes expand to the same value with different index validity. -/
theorem null_routes {cells : Column} {index : Int} (nonnegative : 0 ≤ index)
    (nullCell : cells[index.toNat]? = some none) :
    Mixed.Signed.referenceCell cells none = some none ∧
      Mixed.Signed.referenceCell cells (some index) = some none ∧
      (none : Option Int) ≠ some index :=
  Delta.null_routes nonnegative nullCell

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement
