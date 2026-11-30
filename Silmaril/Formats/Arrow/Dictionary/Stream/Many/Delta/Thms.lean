module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta

/-- Exact wire frames, snapshots, budget transitions and first refusal. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.read_wire success

theorem TraceWire.reference {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    ReferencePrefix trace.fields (fun id => trace.bases.lookup id) trace.events :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.trace_reference wire

/-- The checked array update changes only the named dictionary's lookup. -/
theorem Internal.snapshot_append (bindings : Many.Internal.Bindings) (id query : Int)
    (entries : DictionaryValues) :
    (Internal.snapshot (Internal.appendBinding id entries bindings)).lookup query =
      appendAt (fun key => (Internal.snapshot bindings).lookup key) id entries query :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.snapshot_append bindings id query entries

theorem Internal.binding_fields {bases : Bases} {fields : List Field} {bindings : Many.Internal.Bindings}
    (matched : Many.BindingsMatch bases fields bindings) : bindings.map Prod.fst = fields :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.binding_fields matched

theorem Internal.snapshot_matches {fields : List Field} {bindings : Many.Internal.Bindings}
    (shape : bindings.map Prod.fst = fields) (distinct : (fields.map (·.id)).Nodup) :
    Many.BindingsMatch (Internal.snapshot bindings) fields bindings :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.snapshot_matches shape distinct

theorem append_other {active : Dictionaries} {id query : Int} (different : query ≠ id)
    (entries : DictionaryValues) : appendAt active id entries query = active query := by
  simp [appendAt, different]

/-- A record's typed values use the dictionaries after just its preceding
events, regardless of subsequent updates. -/
theorem ReferencePrefix.record_snapshot {fields : List Field} {active : Dictionaries}
    {earlier later : List Event} {batch : Many.Batch}
    (observed : ReferencePrefix fields active (earlier ++ .record batch :: later)) :
    BatchAt (replay active earlier) fields batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.record_snapshot observed

/-- Later appends preserve the interpretation of all earlier valid indices. -/
theorem ReferencePrefix.record_preserved {fields : List Field} {active : Dictionaries}
    {earlier later : List Event} {batch : Many.Batch}
    (observed : ReferencePrefix fields active (earlier ++ .record batch :: later)) :
    BatchAt (replay active (earlier ++ .record batch :: later)) fields batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta.record_preserved observed

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta
