module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Defs

public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed.Proofs

open Datatype Core Elaboration

theorem ofDeclared {P : Adapter.Prepared} {w : World} {ds} {g : Datatype.Indexed.Schema}
    (src : Adapter.Declared P w g.header.modulePath ds)
    (names : (Source.inductives ds).map (·.name.val) = g.header.names)
    (same : Unique P g) : Exported w g := by
  obtain ⟨s, path, a, _, meaning⟩ := src
  cases a with
  | regular a =>
    exact (same.2.1 _ a.allocated (by rw [← a.same]; exact path) (by rw [← a.same]; exact names)).elim
  | nested a =>
    exact (same.2.2 _ a.allocated (a.path.trans path) (a.members.trans names)).elim
  | indexed a =>
    have eq : a.batch.schema = g := a.same.trans (same.1 _ a.allocated
      (by rw [← a.same]; exact path) (by rw [← a.same]; exact names))
    obtain ⟨h, hc⟩ := meaning
    rw [← eq]
    exact ⟨h, hc⟩

end Silmaril.Logic.Lem.Standard.Variant.Indexed.Proofs
