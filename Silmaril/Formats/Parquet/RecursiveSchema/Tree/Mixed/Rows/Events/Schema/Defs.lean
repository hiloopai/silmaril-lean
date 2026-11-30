module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs

/-! Native mixed Tree groups in the common recursive Arrow Events model. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events

open Arrow.RecursiveSchema (LogicalKind)

@[expose] public section

def leafKind : Kind → LogicalKind
  | .boolean => .boolean
  | .signed kind => .wire kind.arrow

def fields {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (compiled : Compiled schemaLimits snapshot) : List (Arrow.RecursiveSchema.Field LogicalKind) :=
  compiled.schema.fields.map (Repeated.Field.arrowFor leafKind)

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events
