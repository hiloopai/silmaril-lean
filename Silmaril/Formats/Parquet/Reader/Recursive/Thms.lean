module

public import Silmaril.Formats.Parquet.Reader.Recursive.Defs
import Silmaril.Proofs.Formats.Parquet.Reader.Recursive.Prefix
import Silmaril.Proofs.Formats.Parquet.Reader.Recursive.Agreement
import Silmaril.Proofs.Formats.Parquet.Reader.Recursive.Selection

namespace Silmaril.Formats.Parquet.Reader.Recursive

open Arrow.RecursiveSchema (Field FieldKind Schema)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Arrow.RecursiveSchema.Stream.Events (Signature declarations fieldName eraseBatch projectTrace)
open Silmaril.Relational (AlignedColumns)

public section

theorem GroupsFor.events_wire {K Obs Group Failure Error : Type} {fields : List (Field K)} {Value : Field K → Type}
    {groups : GroupsFor fields Value Obs Group Failure Error}
    {events : Σ source : Signature K, Arrow.Events.Trace source Value Error}
    {erase : {s : Signature K} → Arrow.Events.Batch s Value → Obs}
    (exactBatch : ∀ batch valid, erase (AlignedColumns.ofRows (groups.rows batch valid)) = batch)
    (accepted : groups.events = .ok events) : WireFor groups events.1 events.2 erase :=
  Proofs.Formats.Parquet.Reader.Recursive.events_for_wire exactBatch accepted

theorem Groups.events_wire {K : Type} [FieldKind K] {fields : List (Field K)} {Group Failure Error : Type}
    {groups : Groups fields Group Failure Error} {events : Σ source : Signature K, Trace source Error}
    (accepted : groups.events = .ok events) : Wire groups events.1 events.2 :=
  Proofs.Formats.Parquet.Reader.Recursive.events_wire accepted

theorem Prefix.failure {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    {error : Error} (witness : Prefix readGroup report order batches terminal)
    (failed : terminal = .readError error) :
    ∃ group cause, order[batches.length]? = some group ∧
      readGroup group = .error cause ∧ report group cause = error :=
  Proofs.Formats.Parquet.Reader.Recursive.prefix_failure witness failed

theorem Prefix.groups {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal) :
    List.Forall₂ (fun group batch => readGroup group = .ok batch) (order.take batches.length) batches :=
  Proofs.Formats.Parquet.Reader.Recursive.prefix_groups witness

theorem Prefix.complete {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal) :
    terminal = .eos ↔ order.mapM readGroup = .ok batches :=
  Proofs.Formats.Parquet.Reader.Recursive.prefix_complete witness

theorem Prefix.success {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches expected : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal)
    (accepted : order.mapM readGroup = .ok expected) : batches = expected ∧ terminal = .eos :=
  Proofs.Formats.Parquet.Reader.Recursive.prefix_success witness accepted

theorem Prefix.eos_length {Obs Group Failure Error : Type}
    {readGroup : Group → Except Failure Obs} {report : Group → Failure → Error}
    {order : List Group} {batches : List Obs} {terminal : Arrow.Events.Termination Error}
    (witness : Prefix readGroup report order batches terminal) (ending : terminal = .eos) :
    batches.length = order.length :=
  Proofs.Formats.Parquet.Reader.Recursive.eos_length witness ending

theorem Groups.events_eq_of_complete {K Group Failure Error : Type} [FieldKind K]
    {leftFields rightFields : List (Field K)}
    {left : Groups leftFields Group Failure Error} {right : Groups rightFields Group Failure Error}
    {batches : List Observation} (fields : leftFields = rightFields) (order : left.order = right.order)
    (before : left.order.mapM left.readGroup = .ok batches)
    (after : right.order.mapM right.readGroup = .ok batches) :
    left.events = right.events :=
  Proofs.Formats.Parquet.Reader.Recursive.events_eq_of_complete fields order before after

theorem Selection.declarations_exact (selection : Selection) {source : Signature} {schema : Schema}
    (original : declarations source = schema.fields.map (fun field => (fieldName field, field))) :
    declarations (selection.columns source).schema =
      (selection.schema schema).fields.map (fun field => (fieldName field, field)) := by
  cases selection
  · exact original
  · rfl

theorem Selection.batch_rowCount (selection : Selection) (batch : Observation) :
    (selection.batch batch).rowCount = batch.rowCount := by cases selection <;> rfl

/-- Empty selection retains the exact logical number of zero-width rows in
each original batch. Full selection retains the complete observations. -/
theorem Selection.batches_exact (selection : Selection) {source : Signature} {Failure : Type}
    (events : Trace source Failure) :
    (projectTrace (selection.columns source) events).batches.map eraseBatch =
      (events.batches.map eraseBatch).map selection.batch :=
  Proofs.Formats.Parquet.Reader.Recursive.selected_batches selection events

end

end Silmaril.Formats.Parquet.Reader.Recursive
