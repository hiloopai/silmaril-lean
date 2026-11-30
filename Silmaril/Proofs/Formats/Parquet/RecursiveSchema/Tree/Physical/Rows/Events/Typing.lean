module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Projection.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

open Silmaril.Formats.Parquet
open RecursiveSchema
open Tree.Physical Tree.Physical.Rows Tree.Physical.Rows.Events

private theorem leaf_fits (plan : Repeated.Leaf Tree.Physical.Kind) (value : Tree.Physical.Rows.Value)
    (accepted : (cells.write plan.kind (some value)).isSome = true) :
    CellFits ((Repeated.Field.leaf plan).arrowFor leafKind) (some value) := by
  cases value with
  | leaf payload =>
    by_cases same : payload.kind = plan.kind
    · rw [Repeated.Field.arrowFor, ← same]
      exact .leaf
    · simp [cells, same] at accepted
  | struct _ => simp [cells] at accepted
  | list _ => simp [cells] at accepted

private theorem typing : Tree.Rows.Projection.Typing cells leafKind CellFits RowFits := by
  refine ⟨.nil, .cons, .null, leaf_fits, ?_, ?_⟩
  · intro name nullable children value parts found typed
    cases value <;> simp [cells] at found
    cases found
    exact .record typed
  · intro name nullable child value parts found typed
    cases value <;> simp [cells] at found
    cases found
    exact .list typed

public theorem rows_typed {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Tree.Physical.Compiled schemaLimits snapshot} {limits : Limits} {group : Nat}
    (result : Checked compiled limits group) :
    ∀ row ∈ result.observation.rows, RowFits (fields compiled) row :=
  Tree.Rows.Projection.typed_for typing result.exact.exact

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
