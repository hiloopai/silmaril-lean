module

public import Silmaril.Logic.Lem.Indreln.Source.Chain.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Linked

/-! # Preserving inductive declaration semantics with nominal recursion enabled -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter.OwnsRelations

open Recursion.Nominal

variable {P : Datatype.Adapter.Prepared} {t : Surface.Target}

theorem collect : OwnsRelations (Collect.rules P t) := by
  dsimp only [OwnsRelations]; rintro w s span ts rs cs pub v (⟨x, _⟩ | ⟨_, bad⟩)
  · obtain ⟨_, _, site, _⟩ := x; cases site
  · contradiction

theorem predicate : OwnsRelations (Predicate.rules P t) := by
  dsimp only [OwnsRelations]; rintro w s span ts rs cs pub v (⟨x, _⟩ | ⟨_, bad⟩)
  · obtain ⟨_, _, site, _⟩ := x; cases site
  · contradiction

theorem mutualRec : OwnsRelations (Mutual.rules P t) := by
  dsimp only [OwnsRelations]; rintro w s span ts rs cs pub v (bad | ⟨_, x, _⟩)
  · contradiction
  · obtain ⟨_, impossible, _⟩ := x.site; cases impossible

end Silmaril.Logic.Lem.Indreln.Source.Adapter.OwnsRelations
