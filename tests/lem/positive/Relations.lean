module

public import tests.lem.standard.Supplements
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms

/-! # The shared library supplies cannot override an inductive relation -/

public section
namespace Silmaril.Logic.Lem.Tests.Supplements
open Elaboration Library
open Indreln.Source.Adapter (OwnsRelations)

theorem ownsUnfoldr (t) : OwnsRelations (Lists.Unfoldr.rules t) := by
  dsimp only [OwnsRelations]
  rintro _ _ _ _ _ _ _ _ (⟨_, bad, _⟩ | ⟨_, bad⟩)
  · simp [Lists.Unfoldr.accepts, Lists.Unfoldr.selected] at bad
  · exact bad.elim

theorem ownsCollection {D} (lib : Collections.Supply D) (t) : OwnsRelations (Collections.rules lib t) := by
  dsimp only [OwnsRelations]
  rintro _ _ _ _ _ _ _ _ (direct | ⟨_, bad⟩)
  · cases direct with | op _ _ _ _ _ _ origin => cases origin
  · exact bad.elim

theorem ownsRelations (add u t p) : OwnsRelations (setup add u t p).rules := by
  unfold setup
  split
  · split <;> split
    · exact (ownsUnfoldr _).union ((ownsCollection _ _).union (Lem.Standard.Prepared.ownsRelations _) rfl) rfl
    · exact (ownsCollection _ _).union (Lem.Standard.Prepared.ownsRelations _) rfl
    · exact (ownsUnfoldr _).union (Lem.Standard.Prepared.ownsRelations _) rfl
    · exact Lem.Standard.Prepared.ownsRelations _
  · split
    · exact (ownsUnfoldr _).union (Lem.Standard.Prepared.ownsRelations _) rfl
    · exact Lem.Standard.Prepared.ownsRelations _

end Silmaril.Logic.Lem.Tests.Supplements
