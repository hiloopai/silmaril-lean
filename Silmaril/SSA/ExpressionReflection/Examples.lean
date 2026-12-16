module

public import Silmaril.SSA.ExpressionReflection.Thms

/-! A pure map to empty forces its domain to be empty. -/

@[expose] public section

namespace SSA.ExpressionReflection.Examples

/-- One atom, a pure instruction from the atom to zero, and an
effectful instruction from unit to the atom. -/
def sig : Sig :=
  ⟨Unit, Unit, Unit, fun _ => .base (), fun _ => .zero, fun _ => .unit, fun _ => .base ()⟩

theorem empty_context : Possible ([] : Ctx sig) :=
  (possible_iff_model _).2 ⟨⟨fun _ => Empty, fun _ x => Empty.elim x⟩, ⟨()⟩⟩

theorem impossible_input : ¬ Possible ([.base ()] : Ctx sig) :=
  fun h => h ⟨.pop () (.var .z)⟩

example : ¬ Eqv (.inl .unit : Tm sig .imp [] (.sum .unit .unit)) (.inr .unit) :=
  (possible_iff_separate _).mp empty_context

end SSA.ExpressionReflection.Examples
