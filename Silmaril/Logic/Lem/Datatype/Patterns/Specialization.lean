module

import Silmaril.Proofs.Logic.Lem.Datatype.Patterns

/-! # Transporting a nominal pattern inverse across carrier equalities -/

public section
namespace Silmaril.Logic.Lem.Datatype.Specialization

theorem transfer {A B C D : Type} (a : A = C) (b : B = D)
    {mk : B → A} {test : A → Bool} {get : A → B}
    {mk' : D → C} {test' : C → Bool} {get' : C → D}
    (m : HEq mk mk') (t : HEq test test') (g : HEq get get')
    (inv : ∀ x y, x = mk' y ↔ test' x = true ∧ get' x = y) :
    ∀ x y, x = mk y ↔ test x = true ∧ get x = y :=
  Group.Proofs.transfer a b m t g inv

theorem transferZero {A C : Type} (a : A = C)
    {mk : A} {test : A → Bool} {mk' : C} {test' : C → Bool}
    (m : HEq mk mk') (t : HEq test test') (inv : ∀ x, test' x = true ↔ x = mk') :
    ∀ x, test x = true ↔ x = mk :=
  Group.Proofs.transferZero a m t inv

end Silmaril.Logic.Lem.Datatype.Specialization
