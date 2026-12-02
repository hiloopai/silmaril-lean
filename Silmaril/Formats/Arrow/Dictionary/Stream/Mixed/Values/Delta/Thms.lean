module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta

open Many.Internal (forWidth)

/-- The completed events come from contiguous original frames and stop at
the first localized refusal or exact EOS. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.read_wire success

theorem lookup_append (bases : Bases) (id query : Int) (added : Column) :
    (appendBases id added bases).lookup query =
      if query = id then (bases.lookup id).map (fun base => { base with cells := base.cells ++ added })
      else bases.lookup query :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.lookup_append bases id query added

theorem append_other {bases : Bases} {id query : Int} (different : query ≠ id) (added : Column) :
    (appendBases id added bases).lookup query = bases.lookup query := by
  simp [lookup_append, different]

/-- An append preserves the type and every earlier slot of the named base. -/
theorem append_slot {bases : Bases} {id : Int} {base : TypedColumn} {row : Nat}
    (found : bases.lookup id = some base) (within : row < base.cells.length) (added : Column) :
    ∃ after, (appendBases id added bases).lookup id = some after ∧
      after.kind = base.kind ∧ after.cells[row]? = base.cells[row]? := by
  exact ⟨{ base with cells := base.cells ++ added }, by simp [lookup_append, found],
    rfl, List.getElem?_append_left within⟩

theorem replay_append (bases : Bases) (earlier later : List Event) :
    replay bases (earlier ++ later) = replay (replay bases earlier) later :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.replay_append bases earlier later

/-- Later appends preserve the interpretation of all original logical slots. -/
theorem columns_using_after_replay {β : Type} {bases : Bases} {bytes : β → KBytes}
    {fields : List MixedValueField} {nodes : List FieldNode} {logical : List β} {batch : Batch}
    (wire : ColumnsWireUsing bases bytes fields nodes logical batch) (later : List Event) :
    ColumnsWireUsing (replay bases later) bytes fields nodes logical batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.columns_using_after_replay wire later

/-- An absent index and a live index into a null cell have the same expanded
cell and distinct original index observations. -/
theorem null_routes {cells : Column} {index : Int} (nonnegative : 0 ≤ index)
    (nullCell : cells[index.toNat]? = some none) :
    Signed.referenceCell cells none = some none ∧ Signed.referenceCell cells (some index) = some none ∧
      (none : Option Int) ≠ some index := by
  simp [Signed.referenceCell, Int.not_lt.mpr nonnegative, nullCell]

/-- Buffer spans and full-width slots come from the original record frame.
Expansion uses only the per-ID entries available before that record. -/
theorem TraceWire.record_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ offset size message,
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases earlier) message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.record_at wire events

/-- Replaying subsequent appends preserves the batch and the interpretation
of its original optional indices, including indices selecting null cells. -/
theorem TraceWire.record_preserved {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {batch : Batch}
    (events : trace.events = earlier ++ .record batch :: later) :
    ∃ offset size message,
      MessageWire (forWidth limits.many trace.fields.length) input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases earlier) message batch ∧
      RecordWire input (offset + 8 + size) trace.fields (replay trace.bases trace.events) message batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.record_preserved wire events

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta
