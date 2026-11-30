module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
public import Silmaril.Formats.Parquet.Reader.Recursive.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Read

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

open Silmaril.Relational

public section

theorem read_open_error {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {cause : Repeated.Error} (original : Physical.openFile schemaLimits bytes = .error cause) :
    read schemaLimits limits bytes = .error (.openError cause) := by
  simp [read, original]

theorem readProjected_open_error {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {cause : Repeated.Error} (original : Physical.openFile schemaLimits bytes = .error cause)
    (selection : (source : Signature) → Scan.Projection source) :
    readProjected schemaLimits limits bytes selection = .error (.openError cause) := by
  simp [readProjected, Arrow.RecursiveSchema.Stream.Events.project, read_open_error original, Except.map]

theorem readSource_wire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {events : Σ source : Signature, Trace source}
    (accepted : readSource limits compiled = .ok events) : SourceWire limits compiled events.1 events.2 :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.readSource_wire accepted

theorem SourceWire.failure {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot}
    {source : Signature} {events : Trace source} {ordinal : Nat} {cause : Rows.Error}
    (wire : SourceWire limits compiled source events)
    (failed : events.termination = .readError (.group ordinal cause)) :
    ordinal = events.batches.length ∧ readGroupChecked compiled limits ordinal = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.failure wire failed

theorem read_wire {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {events : Σ source : Signature, Trace source} (accepted : read schemaLimits limits bytes = .ok events) :
    ∃ opened, Physical.openFile schemaLimits bytes = .ok opened ∧ SourceWire limits opened.schema events.1 events.2 :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.read_wire accepted

theorem readProjected_wire {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (accepted : readProjected schemaLimits limits bytes selection = .ok events) :
    ProjectedWire schemaLimits limits bytes selection events :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.readProjected_wire accepted

/-- Each batch is the positional view of the original checked group, with
its explicit row count and all the original leaf proofs on the source. -/
theorem ProjectedWire.groups {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) :
    ∃ source opened, Physical.openFile schemaLimits bytes = .ok opened ∧
      List.Forall₂ (fun group batch => ∃ result,
        readGroupChecked opened.schema limits group = .ok result ∧
        batch = projectObservation (selection source) result.observation)
        ((List.range opened.snapshot.groupCount).take events.2.batches.length)
        (events.2.batches.map eraseBatch) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.projected_groups wire

theorem ProjectedWire.complete {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    (wire : ProjectedWire schemaLimits limits bytes selection events) (ending : events.2.termination = .eos) :
    ∃ opened, Physical.openFile schemaLimits bytes = .ok opened ∧ events.2.batches.length = opened.snapshot.groupCount :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.projected_complete wire ending

theorem projected_failure {schemaLimits : Snapshot.Limits} {limits : Limits} {bytes : Bytes}
    {selection : (source : Signature) → Scan.Projection source} {events : Σ source : Signature, Trace source}
    {ordinal : Nat} {cause : Rows.Error} (wire : ProjectedWire schemaLimits limits bytes selection events)
    (failed : events.2.termination = .readError (.group ordinal cause)) :
    ordinal = events.2.batches.length ∧
      ∃ opened, Physical.openFile schemaLimits bytes = .ok opened ∧
        readGroupChecked opened.schema limits ordinal = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.projected_failure wire failed

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
