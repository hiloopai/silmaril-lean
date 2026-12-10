module

public import Silmaril.Logic.Isabelle.Logics.LK0.Derivations.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations.Examples

/-! # Native Gentzen closure and simulation of first-order natural deduction -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0

variable {k : ℕ} {Γ : List FirstOrder.Judgment}

theorem gentzen_closed : Consequence.Gentzen.Closed Consequence.Gentzen.defaultRules (proves Γ (k := k)) :=
  Proofs.Logic.Isabelle.Logics.LK0.Derivations.closed

theorem of_nd {γ : List (Consequence.FirstOrder.ND.Seq signature)} {j}
    (d : (Consequence.FirstOrder.ND.system signature).derives γ j) :
    FirstOrder.system.derives (γ.map Native.judgment) (Native.judgment j) :=
  Proofs.Logic.Isabelle.Logics.LK0.Derivations.of_nd d

/-- A nullary function supplies a term even at empty scope. -/
theorem all_ex (p : Formula (k + 1)) : proves [] [.all p] [.ex p] :=
  Proofs.Logic.Isabelle.Logics.LK0.Derivations.all_ex p

theorem equality_symmetry (a b : Term k) : proves [] [] [.imp (.eq a b) (.eq b a)] :=
  Proofs.Logic.Isabelle.Logics.LK0.Derivations.equality_symmetry a b

theorem unique_description (a : Term k) :
    FirstOrder.system.derives []
      (FirstOrder.claim [] (.termEq (.the (.eq (.var 0) a.shift)) a)) :=
  Proofs.Logic.Isabelle.Logics.LK0.Derivations.unique_description a

end Silmaril.Logic.Isabelle.Logics.LK0
