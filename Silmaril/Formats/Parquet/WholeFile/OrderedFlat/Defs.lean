module

/-! Pure ordered-flat table abstraction.

This module intentionally contains no Parquet validity relation or wire
admission. A checked format layer must supply the source-indexed snapshot,
leaf bindings, footer row counts, and concrete decoder evidence before using
these carriers.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.OrderedFlat

structure Leaf where
  Value : Type
  name : String

structure Schema where
  width : Nat
  leaf : Fin width → Leaf

abbrev Row (schema : Schema) := (index : Fin schema.width) →
  Option (schema.leaf index).Value

structure Group (schema : Schema) where
  rows : List (Row schema)

def Observation (schema : Schema) := List (Row schema)

def flatten {schema : Schema} (groups : List (Group schema)) : Observation schema :=
  groups.map (·.rows) |>.flatten

end Silmaril.Formats.Parquet.WholeFile.OrderedFlat
