module

import Silmaril.Semantics.Categories.Duoidal.Examples.Brookes.Thms

namespace Silmaril.Proofs.Semantics.Categories.Duoidal.Examples.Brookes

open CategoryTheory Silmaril.Semantics.Brookes
open Silmaril.Semantics.Categories.Duoidal.Examples.Brookes

universe u
variable {Store : Type u}

example : Quiver.IsThin (Command Store) := inferInstance

example (first second : Command Store) :
    (sequential Store).tensorObj first second = Command.seq first second := rfl

example (first second : Command Store) :
    (parallel Store).tensorObj first second = Command.parallel first second := rfl

example : IsIso (duoidal Store).u := by
  rw [unitComparison_eq_id]
  infer_instance

example : IsIso (duoidal Store).μ :=
  inferInstanceAs (IsIso ((sequential Store).leftUnitor Command.skip).hom)

example : IsIso (duoidal Store).δ :=
  inferInstanceAs (IsIso ((parallel Store).leftUnitor Command.skip).inv)

example : staged ⟶ independent :=
  (duoidal Nat).χ (transition 1 2) Command.skip Command.skip (transition 0 1)

example : ¬ IsIso ((duoidal Nat).χ (transition 1 2) Command.skip Command.skip (transition 0 1)) :=
  interchange_not_isIso

#print axioms duoidal
#print axioms unitComparison_eq_id
#print axioms exchange
#print axioms staged_word
#print axioms reverse_word
#print axioms reverse_schedule
#print axioms no_reverse_hom
#print axioms interchange_not_isIso

end Silmaril.Proofs.Semantics.Categories.Duoidal.Examples.Brookes
