module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Defs

/-! Abstract recursive Arrow declarations and cells for native physical
rows. The binary leaf kind describes opaque byte strings. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events

open Arrow.RecursiveSchema (Field FieldKind)
open Arrow.RecursiveSchema.Stream.Events (TypedValue)

@[expose] public section

inductive LogicalKind where
  | wire (kind : Arrow.RecursiveSchema.Wire.Kind)
  | boolean
  | binary
  deriving DecidableEq, BEq, Repr

instance : FieldKind LogicalKind where
  ofWire := .wire
  isBoolean := (· = .boolean)

def leafKind : Physical.Kind → LogicalKind
  | .mixed .boolean => .boolean
  | .mixed (.signed kind) => .wire kind.arrow
  | .byteArray => .binary

def fields {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (compiled : Compiled schemaLimits snapshot) : List (Arrow.RecursiveSchema.Field LogicalKind) :=
  compiled.schema.fields.map (Repeated.Field.arrowFor leafKind)

inductive CellFits : Arrow.RecursiveSchema.Field LogicalKind → Option Rows.Value → Prop where
  | null {name kind children} : CellFits (.node name true kind children) none
  | leaf {name nullable payload} :
      CellFits (.node name nullable (leafKind payload.kind) []) (some (.leaf payload))
  | record {name nullable children values} :
      List.Forall₂ CellFits children values →
      CellFits (.node name nullable (.wire .struct) children) (some (.struct values))
  | list {name nullable child elements} :
      List.Forall₂ CellFits (List.replicate elements.length child) elements →
      CellFits (.node name nullable (.wire .list) [child]) (some (.list elements))

abbrev RowFits := List.Forall₂ CellFits
abbrev ValueFor := TypedValue CellFits

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events
