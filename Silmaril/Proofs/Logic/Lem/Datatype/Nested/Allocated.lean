module

public import Silmaril.Logic.Lem.Datatype.Adapter.Thms

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Elaboration

theorem iteration {P : Prepared} {v : World} {path ds names}
    (src : Declared P v path ds) (members : (Source.inductives ds).map (·.name.val) = names)
    (regular : ∀ f ∈ P.families, f.schema.header.modulePath = path → f.schema.header.names ≠ names)
    (indexed : ∀ f ∈ P.indexed, f.schema.header.modulePath = path → f.schema.header.names ≠ names) :
    ∃ s, s.path = path ∧ ∃ a : NestedAllocation P s ds,
      (Assigned.nested a).pub.valid s ∧ Nested.Link.Exposes v.frame a.original := by
  obtain ⟨s, atPath, a, valid, meaning⟩ := src
  cases a with
  | nested a => exact ⟨s, atPath, a, valid, meaning⟩
  | regular a => exact (regular _ a.allocated (by rw [← a.same]; exact atPath) (by rw [← a.same]; exact members)).elim
  | indexed a => exact (indexed _ a.allocated (by rw [← a.same]; exact atPath) (by rw [← a.same]; exact members)).elim

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
