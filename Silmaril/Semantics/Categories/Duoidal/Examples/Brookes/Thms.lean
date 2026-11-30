module

public import Silmaril.Semantics.Categories.Duoidal.Examples.Brookes.Defs

public section

namespace Silmaril.Semantics.Categories.Duoidal.Examples.Brookes

open CategoryTheory Silmaril.Semantics.Brookes

/-- The two units are both skip, and their comparison is the identity. -/
theorem unitComparison_eq_id (Store : Type*) :
    (duoidal Store).u = 𝟙 (Command.skip : Command Store) := rfl

/-- There is no inclusion morphism back from the independent lanes to the staged barrier. -/
theorem no_reverse_hom : IsEmpty (independent ⟶ staged) :=
  ⟨fun f => no_reverse_inclusion (leOfHom f)⟩

/-- Interchange at the two atomic transitions is noninvertible. -/
theorem interchange_not_isIso :
    ¬ IsIso ((duoidal Nat).χ (transition 1 2) Command.skip Command.skip (transition 0 1)) :=
  fun ⟨⟨inverse, _, _⟩⟩ => no_reverse_hom.false inverse

end Silmaril.Semantics.Categories.Duoidal.Examples.Brookes
