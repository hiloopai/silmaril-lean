module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Events.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Silmaril.Relational
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream.Events (eraseBatch declarations project projectTrace)
open Parquet.Reader.Recursive (Groups Wire)
open Tree.Rows.Events (projectObservation)

@[expose] public section

inductive Error where
  | openError (original : Repeated.Error)
  | group (ordinal : Nat) (original : Rows.Error)
  deriving DecidableEq, Repr

abbrev Signature := Arrow.RecursiveSchema.Stream.Events.Signature LogicalKind
abbrev Trace (source : Signature) := Parquet.Reader.Recursive.Trace source Error
abbrev EventStream := Parquet.Reader.Recursive.EventStream Error LogicalKind

def CheckedRead {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Tree.Rows.Limits) (compiled : Compiled schemaLimits snapshot) (group : Nat) (batch : Observation) : Prop :=
  ∃ result, readGroupChecked compiled limits group = .ok result ∧ result.observation = batch

def sourceOf {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Tree.Rows.Limits) (compiled : Compiled schemaLimits snapshot) :
    Groups (fields compiled) Nat Rows.Error Error :=
  ⟨List.range snapshot.groupCount, readGroup compiled limits, Error.group, by
    intro group batch accepted
    obtain ⟨result, _, rfl⟩ := readGroup_checked accepted
    exact ⟨result.exact.count, rows_typed result⟩⟩

def readSource {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Tree.Rows.Limits) (compiled : Compiled schemaLimits snapshot) : EventStream :=
  (sourceOf limits compiled).events

def read (schemaLimits : Snapshot.Limits) (limits : Tree.Rows.Limits) (bytes : Bytes) : EventStream :=
  match Mixed.openFile schemaLimits bytes with
  | .error cause => .error (.openError cause)
  | .ok source => readSource limits source.schema

/-- Read every original leaf before applying an ordered top-level selection. -/
def readProjected (schemaLimits : Snapshot.Limits) (limits : Tree.Rows.Limits) (bytes : Bytes)
    (selection : (source : Signature) → Scan.Projection source) : EventStream :=
  project (read schemaLimits limits bytes) selection

structure SourceWire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Tree.Rows.Limits) (compiled : Compiled schemaLimits snapshot)
    (source : Signature) (events : Trace source) : Prop where
  logical : Wire (sourceOf limits compiled) source events
  groups : List.Forall₂ (CheckedRead limits compiled)
    ((List.range snapshot.groupCount).take events.batches.length) (events.batches.map eraseBatch)

structure ProjectedWire (schemaLimits : Snapshot.Limits) (limits : Tree.Rows.Limits) (bytes : Bytes)
    (selection : (source : Signature) → Scan.Projection source) (events : Σ source, Trace source) : Prop where
  original : ∃ (opened : Source schemaLimits bytes) (source : Signature) (trace : Trace source),
    Mixed.openFile schemaLimits bytes = .ok opened ∧
    SourceWire limits opened.schema source trace ∧
    events = ⟨(selection source).schema, projectTrace (selection source) trace⟩ ∧
    declarations events.1 = List.ofFn (fun i => source.kind ((selection source).index i)) ∧
    events.2.batches.map eraseBatch = (trace.batches.map eraseBatch).map (projectObservation (selection source)) ∧
    events.2.termination = trace.termination

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
