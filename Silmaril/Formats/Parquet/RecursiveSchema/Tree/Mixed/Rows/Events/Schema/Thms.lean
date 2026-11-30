module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Defs
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Typing

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Arrow.RecursiveSchema.Batch.Rows (RowFits)

public theorem rows_typed {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled schemaLimits snapshot} {limits : Tree.Rows.Limits} {group : Nat}
    (result : Checked compiled limits group) :
    ∀ row ∈ result.observation.rows, RowFits (fields compiled) row :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.rows_typed result

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
