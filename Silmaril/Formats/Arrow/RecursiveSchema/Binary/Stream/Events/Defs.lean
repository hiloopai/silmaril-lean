module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms

/-! Native ordinary Binary IPC as positional Arrow Events. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events

open Silmaril.Relational
open RecursiveSchema.Stream.Events
  (TypedValue signature ofBatchWith eraseBatchWith terminal projectTrace projectObservation)

@[expose] public section

abbrev Signature := RecursiveSchema.Stream.Events.Signature Kind
abbrev ValueFor := TypedValue Rows.CellFits
abbrev Trace (source : Signature) := Arrow.Events.Trace source ValueFor Stream.Error
abbrev EventStream := Arrow.Events.EventStream (Option String) ValueFor Stream.Error

def ofTrace {limits : Limits} {input : KBytes} (source : Stream.Trace)
    (wire : Stream.TraceWire limits input source) : Trace (signature source.schema.fields) :=
  ⟨source.batches.attach.map (fun record =>
    ofBatchWith source.schema.fields record.val.observed (by
      obtain ⟨_, _, _, _, physical, same⟩ := wire.chain.record_of_mem record.property
      rw [same]
      exact physical.typed)), terminal source.terminal⟩

/-- Decode and validate all source fields before applying a positional view. -/
def read (limits : Limits) (input : KBytes) : EventStream :=
  match original : Stream.readTrace limits input with
  | .error error => .error (.schema error)
  | .ok source =>
    .ok ⟨signature source.schema.fields, ofTrace (limits := limits) (input := input) source (by exact RecursiveSchema.Binary.Stream.readTrace_wire original)⟩

def readProjected (limits : Limits) (input : KBytes)
    (selection : (source : Signature) → Scan.Projection source) : EventStream :=
  RecursiveSchema.Stream.Events.project (read limits input) selection

def eraseBatch {source : Signature} (event : Arrow.Events.Batch source ValueFor) : Rows.Observation :=
  eraseBatchWith event

abbrev unprojected (source : Stream.Trace) : Signature := signature source.schema.fields

structure ReadWire (limits : Limits) (input : KBytes)
    (selection : (source : Signature) → Scan.Projection source)
    (events : Σ source : Signature, Trace source) : Prop where
  original : ∃ (source : Stream.Trace) (wire : Stream.TraceWire limits input source),
    Stream.readTrace limits input = .ok source ∧
    events = ⟨(selection (unprojected source)).schema,
      projectTrace (selection (unprojected source)) (ofTrace source wire)⟩ ∧
    events.2.batches.map eraseBatch = source.batches.map
      (fun record => projectObservation (selection (unprojected source)) record.observed) ∧
    events.2.termination = terminal source.terminal

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events
