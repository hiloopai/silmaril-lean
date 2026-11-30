module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Defs
public import Silmaril.Formats.Parquet.Reader.Recursive.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Read

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Silmaril.Relational
open Arrow.RecursiveSchema.Stream.Events (eraseBatch)
open Tree.Rows.Events (projectObservation)

public section

theorem read_open_error {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {cause : Repeated.Error} (original : Mixed.openFile schemaLimits bytes = .error cause) :
    read schemaLimits limits bytes = .error (.openError cause) := by
  simp [read, original]

theorem readProjected_open_error {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {cause : Repeated.Error} (original : Mixed.openFile schemaLimits bytes = .error cause)
    (selection : (source : Signature) → Scan.Projection source) :
    readProjected schemaLimits limits bytes selection = .error (.openError cause) := by
  simp [readProjected, Arrow.RecursiveSchema.Stream.Events.project, read_open_error original, Except.map]

theorem readProjected_id (schemaLimits : Snapshot.Limits) (limits : Tree.Rows.Limits) (bytes : Bytes) :
    readProjected schemaLimits limits bytes Scan.Projection.id = read schemaLimits limits bytes :=
  Arrow.RecursiveSchema.Stream.Events.project_id _

/-- The complete batches correspond one for one to checked native groups, in
original footer order, including explicit zero-row groups. -/
theorem readSource_wire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Compiled schemaLimits snapshot}
    {events : Σ source : Signature, Trace source}
    (accepted : readSource limits compiled = .ok events) : SourceWire limits compiled events.1 events.2 :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.readSource_wire accepted

theorem readSource_complete {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Compiled schemaLimits snapshot}
    {events : Σ source : Signature, Trace source}
    (accepted : readSource limits compiled = .ok events) :
    events.2.termination = .eos ↔
      (List.range snapshot.groupCount).mapM (readGroup compiled limits) =
        .ok (events.2.batches.map eraseBatch) :=
  (readSource_wire accepted).logical.completed.complete

theorem SourceWire.failure {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Compiled schemaLimits snapshot}
    {source : Signature} {events : Trace source} {ordinal : Nat} {cause : Rows.Error}
    (wire : SourceWire limits compiled source events)
    (failed : events.termination = .readError (.group ordinal cause)) :
    ordinal = events.batches.length ∧ readGroupChecked compiled limits ordinal = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.failure wire failed

theorem read_wire {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {events : Σ source : Signature, Trace source}
    (accepted : read schemaLimits limits bytes = .ok events) :
    ∃ opened, Mixed.openFile schemaLimits bytes = .ok opened ∧ SourceWire limits opened.schema events.1 events.2 :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.read_wire accepted

theorem readProjected_wire {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (accepted : readProjected schemaLimits limits bytes selection = .ok events) :
    ProjectedWire schemaLimits limits bytes selection events :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.readProjected_wire accepted

/-- Every selected batch is the exact positional view of its original
checked group, with row count preserved even when width is zero. -/
theorem ProjectedWire.groups {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) :
    ∃ source opened, Mixed.openFile schemaLimits bytes = .ok opened ∧
      List.Forall₂ (fun group batch => ∃ result,
        readGroupChecked opened.schema limits group = .ok result ∧
        batch = projectObservation (selection source) result.observation)
        ((List.range opened.snapshot.groupCount).take events.2.batches.length)
        (events.2.batches.map eraseBatch) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.projected_groups wire

theorem projected_failure {schemaLimits : Snapshot.Limits} {limits : Tree.Rows.Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    {ordinal : Nat} {cause : Rows.Error} (wire : ProjectedWire schemaLimits limits bytes selection events)
    (failed : events.2.termination = .readError (.group ordinal cause)) :
    ordinal = events.2.batches.length ∧
      ∃ opened, Mixed.openFile schemaLimits bytes = .ok opened ∧
        readGroupChecked opened.schema limits ordinal = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.projected_failure wire failed

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
