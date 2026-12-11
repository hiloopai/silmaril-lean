module

public import Silmaril.Logic.Lem.Library.Collections.Map.Defs

/-! # Quantifying over Map entries and over arbitrary pairs -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Map

variable {K V : Type} (m : Table K V) (P : K → V → Prop)

/-- The ordinary Map.all body with value equality interpreted as identity. -/
def allPairs : Prop := ∀ k v, P k v ∧ m k = some v

/-- The ordinary Map.any body under the same interpretation. -/
def anyPair : Prop := ¬ allPairs m (fun k v => ¬ P k v)

/-- Universal quantification restricted to entries of the map. -/
def allEntries : Prop := ∀ p ∈ graph m, P p.1 p.2

/-- Existential quantification restricted to entries of the map. -/
def anyEntry : Prop := ∃ p ∈ graph m, P p.1 p.2

end Silmaril.Logic.Lem.Library.Collections.Map
