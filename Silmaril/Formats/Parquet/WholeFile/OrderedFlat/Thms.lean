module

public import Silmaril.Formats.Parquet.WholeFile.OrderedFlat.Defs

/-! Structural laws for ordered heterogeneous flat observations. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.OrderedFlat

theorem group_alignment {schema : Schema} (group : GroupWitness schema)
    (index : Fin schema.width) :
    (group.rows.map (fun row => row index)).length = group.rows.length :=
  group.aligned index

theorem all_groups {schema : Schema} (derivation : Derivation schema)
    (index : Nat) (bound : index < derivation.groups.length) :
    ∃ witness, derivation.groups[index]? = some witness :=
  derivation.allGroups index bound

theorem valid_of_derivation {schema : Schema} (derivation : Derivation schema) :
    valid schema derivation.source
      ((derivation.groups.map (·.rows)).flatten) := by
  exact ⟨derivation, rfl, rfl⟩

end Silmaril.Formats.Parquet.WholeFile.OrderedFlat
