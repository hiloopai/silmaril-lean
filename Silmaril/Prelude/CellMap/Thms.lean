module

public import Silmaril.Prelude.CellMap.Defs
public import Mathlib.Data.Set.Subsingleton
import Silmaril.Proofs.Prelude.CellMap

/-! # Laws of the shared singleton cell policy -/

@[expose] public section

namespace Silmaril.CellMap

universe u v

variable {Addr : Type u} {α : Type v}

@[simp] theorem singletonValue?_singleton (value : α) :
    singletonValue? ({value} : Set α) = some value :=
  Proofs.Prelude.CellMap.singletonValue?_of_eq_singleton rfl

theorem singletonValue?_eq_some_iff {x : Set α} {value : α} :
    singletonValue? x = some value ↔ x = {value} :=
  Proofs.Prelude.CellMap.singletonValue?_eq_some_iff

theorem singletonValue?_eq_none_iff {x : Set α} :
    singletonValue? x = none ↔ ¬ ∃ value, x = {value} :=
  Proofs.Prelude.CellMap.singletonValue?_eq_none_iff

@[simp] theorem singletonValue?_empty : singletonValue? (∅ : Set α) = none :=
  Proofs.Prelude.CellMap.singletonValue?_empty

/-- An ambiguous cell reads `none`. -/
theorem singletonValue?_of_not_subsingleton {x : Set α} (h : ¬ x.Subsingleton) :
    singletonValue? x = none :=
  Proofs.Prelude.CellMap.singletonValue?_of_not_subsingleton h

/-- On a cell with at most one value, membership is the graph of the policy. -/
theorem mem_iff_singletonValue?_eq_some {x : Set α} (hx : x.Subsingleton) {value : α} :
    value ∈ x ↔ singletonValue? x = some value :=
  Proofs.Prelude.CellMap.mem_iff_singletonValue?_eq_some hx

@[simp] theorem determinizeReader_apply (c : CellMap Addr α) (address : Addr) :
    c.determinizeReader address = singletonValue? (c address) := rfl

/-- On a cell with at most one value, the reader is the graph of the fiber. -/
theorem mem_iff_determinizeReader_eq_some (c : CellMap Addr α) {address : Addr}
    (h : (c address).Subsingleton) {value : α} :
    value ∈ c address ↔ c.determinizeReader address = some value :=
  mem_iff_singletonValue?_eq_some h

end Silmaril.CellMap
