module

public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Thms

/-! Admission for projecting one resolved table into the relational table catalog. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.Projection

variable {L : Language} (t : Table L)

/-- D2 uses exact equality on normalized identifiers. -/
def normalize (name : String) : String :=
  String.ofList (nameKey name)

def column (i : Fin t.width) : Column Affinity t.mode :=
  { t.column i with name := normalize (t.column i).name }

/-- D2 evaluates a single layer of generated columns. -/
def Direct : Prop :=
  ∀ i, ∀ j ∈ (t.source i).dependencies, t.supplied j

/-- D2 uses the column collation for key equality. Include the primary key
even when it has no secondary tree. -/
def CollationsAgree : Prop :=
  ∀ k ∈ t.primaryKey?.toList ++ t.uniqueKeys.map (·.key), ∀ term ∈ k.columns,
    nameKey term.collation = nameKey (t.collation term.value)

def hasDefault {n : Nat} : Source L n → Bool
  | .supplied value => value.isSome
  | .generated .. => false

/-- A table-only projection cannot enforce a separately created UNIQUE index.
Exclude all CREATE INDEX declarations and supplied defaults in this profile. -/
def Supported : Prop :=
  Direct t ∧ CollationsAgree t ∧ t.created = [] ∧
    ∀ i, hasDefault (t.source i) = false

instance : Decidable (Direct t) := by unfold Direct Table.supplied; infer_instance
instance : Decidable (CollationsAgree t) := by unfold CollationsAgree; infer_instance
instance : Decidable (Supported t) := by unfold Supported; infer_instance

end Silmaril.SQLite.Relational.Resolved.Projection
