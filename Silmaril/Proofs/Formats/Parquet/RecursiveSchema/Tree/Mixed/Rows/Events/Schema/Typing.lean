module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.RecursiveSchema
open Tree.Mixed Tree.Mixed.Rows Tree.Mixed.Rows.Events
open Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows (CellFits RowFits)

private theorem leaf_fits (plan : Repeated.Leaf Tree.Mixed.Kind) (value : Tree.Mixed.Rows.Value)
    (accepted : (cells.write plan.kind (some value)).isSome = true) :
    CellFits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value) := by
  cases plan with
  | mk site kind steps =>
    cases kind with
    | boolean =>
      cases value <;> simp [cells] at accepted
      rw [Repeated.Field.arrowFor, leafKind]
      exact .boolean (by rfl)
    | signed kind =>
      cases kind <;> cases value <;> simp [cells] at accepted
      · rw [Repeated.Field.arrowFor, leafKind, RecursiveSchema.Kind.arrow]
        exact .int32
      · rw [Repeated.Field.arrowFor, leafKind, RecursiveSchema.Kind.arrow]
        exact .int64

public theorem rows_typed {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Tree.Mixed.Compiled schemaLimits snapshot} {limits : Tree.Rows.Limits} {group : Nat}
    (result : Checked compiled limits group) :
    ∀ row ∈ result.observation.rows, RowFits (fields compiled) row :=
  Tree.Rows.Projection.traceFor_typed cells leafKind leaf_fits rfl rfl result.exact.exact

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
