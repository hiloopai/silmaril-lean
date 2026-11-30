module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Defs
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Typing

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

public section

theorem rows_typed {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled schemaLimits snapshot} {limits : Limits} {group : Nat}
    (result : Checked compiled limits group) :
    ∀ row ∈ result.observation.rows, RowFits (fields compiled) row :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.rows_typed result

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
