module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Indreln.Source.Chain.Nominal
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs

/-! # Both declaration judgments in an OCaml Light development -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Indreln.Source
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {want : Elaboration.Key → Bool}

/-- The traversal installer cannot authorize an inductive relation. -/
theorem ownsRelations : Adapter.OwnsRelations (rules P t want) := by
  dsimp only [Adapter.OwnsRelations]; rintro w s loc ts rs cs pub v (bad | ⟨_, x, _⟩)
  · contradiction
  · obtain ⟨_, impossible, _⟩ := x.site; cases impossible

/-- Adding mapped inductive relations cannot bypass the check of any
selected nominal right-hand side. -/
theorem Owns.mapped (level : String → Nat) : Owns P (Mapped.policy t level) want := by
  intro _ _ _ _ _ _ _ _
  refine ⟨?_, fun _ e => e.elim⟩
  rintro ⟨_, _, _, _, _, _, _, bad, _⟩; cases bad

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
