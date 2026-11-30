module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Defs
public import Silmaril.Formats.Parquet.Reader.Recursive.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
import Mathlib.Data.List.Forall2

/-! Native physical Tree groups as abstract Arrow Events, with the original
schema and first reached group failure. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

open Silmaril.Relational
open Arrow.RecursiveSchema (Field)
open Arrow.RecursiveSchema.Stream.Events
  (signature declarations fieldName typedRow untypeRow project projectTrace)
open Parquet.Reader.Recursive (GroupsFor WireFor)

@[expose] public section

inductive Error where
  | openError (original : Repeated.Error)
  | group (ordinal : Nat) (original : Rows.Error)
  deriving DecidableEq, Repr

abbrev Signature := Arrow.RecursiveSchema.Stream.Events.Signature LogicalKind
abbrev Trace (source : Signature) := Arrow.Events.Trace source ValueFor Error
abbrev EventStream := Arrow.Events.EventStream (Option String) ValueFor Error

def ofRow {fields : List (Arrow.RecursiveSchema.Field LogicalKind)} {row : Row} (fits : RowFits fields row) :
    Scan.Row (signature fields) ValueFor :=
  typedRow fields row (by exact fits.length_eq.symm) (by intro _ left right; exact fits.get left right)

def table (fields : List (Arrow.RecursiveSchema.Field LogicalKind)) (batch : Observation)
    (fits : ∀ row ∈ batch.rows, RowFits fields row) : Scan.Table (signature fields) ValueFor :=
  batch.rows.attach.map fun row => ofRow (fits _ row.property)

def eraseBatch {source : Signature} (batch : Arrow.Events.Batch source ValueFor) : Observation :=
  ⟨batch.rowCount, batch.toRows.map untypeRow⟩

def sourceOf {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :
    GroupsFor (fields compiled) ValueFor Observation Nat Rows.Error Error :=
  ⟨List.range snapshot.groupCount, readGroup compiled limits, Error.group,
    fun batch => batch.rows.length = batch.rowCount ∧ ∀ row ∈ batch.rows, RowFits (fields compiled) row,
    fun batch fits => table (fields compiled) batch fits.2, by
      intro group batch accepted
      obtain ⟨result, _, rfl⟩ := readGroup_checked accepted
      exact ⟨result.exact.count, rows_typed result⟩⟩

def readSource {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) : EventStream :=
  (sourceOf limits compiled).events

def read (schemaLimits : Snapshot.Limits) (limits : Limits) (bytes : Bytes) : EventStream :=
  match Physical.openFile schemaLimits bytes with
  | .error cause => .error (.openError cause)
  | .ok source => readSource limits source.schema

def readProjected (schemaLimits : Snapshot.Limits) (limits : Limits) (bytes : Bytes)
    (selection : (source : Signature) → Scan.Projection source) : EventStream :=
  project (read schemaLimits limits bytes) selection

def projectObservation {source : Signature} (selection : Scan.Projection source)
    (batch : Observation) : Observation :=
  ⟨batch.rowCount, batch.rows.map (Arrow.RecursiveSchema.Stream.Events.projectCells selection)⟩

def CheckedRead {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) (group : Nat) (batch : Observation) : Prop :=
  ∃ result, readGroupChecked compiled limits group = .ok result ∧ result.observation = batch

structure SourceWire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot)
    (source : Signature) (events : Trace source) : Prop where
  logical : WireFor (sourceOf limits compiled) source events eraseBatch
  groups : List.Forall₂ (CheckedRead limits compiled)
    ((List.range snapshot.groupCount).take events.batches.length) (events.batches.map eraseBatch)

structure ProjectedWire (schemaLimits : Snapshot.Limits) (limits : Limits) (bytes : Bytes)
    (selection : (source : Signature) → Scan.Projection source) (events : Σ source, Trace source) : Prop where
  original : ∃ (opened : Source schemaLimits bytes) (source : Signature) (trace : Trace source),
    Physical.openFile schemaLimits bytes = .ok opened ∧
    SourceWire limits opened.schema source trace ∧
    events = ⟨(selection source).schema, projectTrace (selection source) trace⟩ ∧
    declarations events.1 = List.ofFn (fun i => source.kind ((selection source).index i)) ∧
    events.2.batches.map eraseBatch = (trace.batches.map eraseBatch).map (projectObservation (selection source)) ∧
    events.2.termination = trace.termination

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
