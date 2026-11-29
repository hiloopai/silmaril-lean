module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Defs
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows.Typing

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection

open Arrow.RecursiveSchema.Batch.Rows (Row RowFits CellFits Value)
open Arrow.RecursiveSchema (FieldKind)

public section

theorem typed_for {K A Payload V : Type} [FieldKind A]
    {model : Occurrences.Cells K Payload V} {kindOf : K → A}
    {fits : Arrow.RecursiveSchema.Field A → Option V → Prop}
    {rowsFit : List (Arrow.RecursiveSchema.Field A) → List (Option V) → Prop}
    (typing : Typing model kindOf fits rowsFit)
    {widths : Array Nat} {fieldCount depth : Nat} {schema : List (Repeated.Field K)}
    {rows : List (List (Option V))} {out : Traces Payload}
    (accepted : traceFor model widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, rowsFit (schema.map (Repeated.Field.arrowFor kindOf)) row :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows.typed_for typing accepted

theorem traceFor_typed {K A Payload : Type} [FieldKind A]
    (model : Occurrences.Cells K Payload Value) (leafKind : K → A)
    (leafFits : ∀ (plan : Repeated.Leaf K) value,
      (model.write plan.kind (some value)).isSome = true →
      CellFits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value))
    (structs : model.structCells = Value.structCells) (lists : model.listCells = Value.listCells)
    {widths : Array Nat} {fieldCount depth : Nat} {schema : List (Repeated.Field K)}
    {rows : List Row} {out : Traces Payload}
    (accepted : traceFor model widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, RowFits (schema.map (Repeated.Field.arrowFor leafKind)) row :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows.traceFor_typed model leafKind leafFits structs lists accepted

/-- An accepted physical projection certifies the recursive Arrow cells
against the same schema from which it derives the signed leaf traces. -/
theorem trace_typed {widths : Array Nat} {fieldCount depth : Nat} {schema : List Repeated.Field}
    {rows : List Row} {out : Traces} (accepted : trace widths fieldCount depth schema rows = some out) :
    ∀ row ∈ rows, RowFits (schema.map Repeated.Field.arrow) row :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Rows.trace_typed accepted

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection
