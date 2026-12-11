module

public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Allocated

/-! # Recovering a nested constructor family in the final frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Elaboration

/-- Only exclude competing schemas for this path and ordered group. -/
abbrev OnlyNestedAt (P : Prepared) (path : Key) (names : List String) :=
  (∀ f ∈ P.families, f.schema.header.modulePath = path → f.schema.header.names ≠ names) ∧
  (∀ f ∈ P.indexed, f.schema.header.modulePath = path → f.schema.header.names ≠ names)

/-- Existence comes from the installation, including its exact source fields
and the constructor equation for every tag and type assignment. -/
theorem Declared.iteration {P : Prepared} {v : World} {path ds names}
    (src : Declared P v path ds) (members : (Source.inductives ds).map (·.name.val) = names)
    (only : OnlyNestedAt P path names) :
    ∃ s, s.path = path ∧ ∃ a : NestedAllocation P s ds,
      (Assigned.nested a).pub.valid s ∧ Nested.Link.Exposes v.frame a.original :=
  Proofs.iteration src members only.1 only.2

end Silmaril.Logic.Lem.Datatype.Adapter
