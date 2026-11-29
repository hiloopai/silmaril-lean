module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs
import Silmaril.Semantics.Relational.Scan.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events

open Silmaril.Relational
open Silmaril.Formats.Arrow.RecursiveSchema (Field FieldKind)
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events

theorem untype_projectRow {K V : Type} {fits : Formats.Arrow.RecursiveSchema.Field K → Option V → Prop}
    {source : Signature K} (selection : Scan.Projection source) (row : Scan.Row source (TypedValue fits)) :
    untypeRow (selection.projectRow row) = projectCells selection (untypeRow row) := by
  unfold untypeRow projectCells
  apply congrArg List.ofFn
  funext index
  rw [List.getElem?_ofFn, dite_eq_left (selection.index index).isLt]
  rfl

theorem eraseBatchWith_projectColumns {K V : Type} {source : Signature K}
    {fits : Field K → Option V → Prop} (selection : Scan.Projection source)
    (batch : Formats.Arrow.Events.Batch source (TypedValue fits)) :
    eraseBatchWith (selection.projectColumns batch) = projectObservation selection (eraseBatchWith batch) := by
  have rows : (selection.projectColumns batch).toRows = selection.project batch.toRows :=
    selection.rowsEquiv_projectColumns batch
  simp only [eraseBatchWith, projectObservation, Scan.Projection.rowCount_projectColumns,
    rows, Scan.Projection.project, List.map_map, Function.comp_def, untype_projectRow]

theorem projectTrace_counts {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Formats.Arrow.Events.Trace source ValueFor Failure) :
    (projectTrace projection trace).batches.map (·.rowCount) =
      trace.batches.map (·.rowCount) := by
  simp only [projectTrace, List.map_map]
  rfl

theorem projectTrace_rows {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (projection : Scan.Projection source)
    (trace : Formats.Arrow.Events.Trace source ValueFor Failure) :
    (projectTrace projection trace).rows = projection.project trace.rows := by
  have rows (batch : BatchEvent source) :
      (projection.projectColumns batch).toRows = projection.project batch.toRows :=
    projection.rowsEquiv_projectColumns batch
  simp only [projectTrace, Formats.Arrow.Events.Trace.rows, List.flatMap_map, Function.comp_def,
    rows, Scan.Projection.project, List.map_flatMap]
  rfl

theorem projectTrace_id {K : Type} {V : Field K → Type} {source : Signature K} {Failure : Type}
    (trace : Formats.Arrow.Events.Trace source V Failure) :
    projectTrace (Scan.Projection.id source) trace = trace := by
  cases trace with
  | mk batches termination =>
    have each (batch : Formats.Arrow.Events.Batch source V) : (Scan.Projection.id source).projectColumns batch = batch := by
      cases batch
      rfl
    have same : (Scan.Projection.id source).projectColumns = id := funext each
    simp only [projectTrace, same]
    exact congrArg (fun columns : List (Formats.Arrow.Events.Batch source V) =>
      (⟨columns, termination⟩ : Formats.Arrow.Events.Trace source V Failure)) (List.map_id batches)

theorem projectTrace_comp {K : Type} [FieldKind K] {source : Signature K} {Failure : Type}
    (first : Scan.Projection source)
    (second : Scan.Projection first.schema) (trace : Formats.Arrow.Events.Trace source ValueFor Failure) :
    projectTrace (first.comp second) trace = projectTrace second (projectTrace first trace) := by
  simp only [projectTrace, List.map_map]
  rfl

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Stream.Events
