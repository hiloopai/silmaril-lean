module

public import Silmaril.Formats.Parquet.WholeFile.Defs

/-! Ordered flat schemas with indexed leaf carriers and per-leaf wire evidence.

This is a compositional substrate. A format profile supplies the leaf values,
its decoder evidence, and the physical feature restrictions separately.
-/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.OrderedFlat

structure Leaf where
  Value : Type
  name : String
  wire : Silmaril.Formats.Bytes → Nat → List (Option Value) → Prop

structure Schema where
  width : Nat
  leaf : Fin width → Leaf

abbrev Row (schema : Schema) := (index : Fin schema.width) →
  Option (schema.leaf index).Value

structure GroupWitness (schema : Schema) where
  rows : List (Row schema)
  wire : ∀ index, schema.leaf index |>.wire .empty 0
    (rows.map (fun row => row index))
  aligned : ∀ index, (rows.map (fun row => row index)).length = rows.length

structure Derivation (schema : Schema) where
  source : Silmaril.Formats.Bytes
  groups : List (GroupWitness schema)
  allGroups : ∀ index, index < groups.length →
    ∃ witness, groups[index]? = some witness

def Observation (schema : Schema) := List (Row schema)

def valid (schema : Schema) : Silmaril.Relational.FormatRelation (Observation schema) :=
  fun source table => ∃ derivation : Derivation schema,
    (derivation.source = source) ∧ ((derivation.groups.map (·.rows)).flatten = table)

end Silmaril.Formats.Parquet.WholeFile.OrderedFlat
