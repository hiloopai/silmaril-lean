module

public import Silmaril.Logic.Consequence.FirstOrder.Completeness.Thms
public import Silmaril.Logic.Isabelle.Logics.LK0.Derivations.Thms
public import Silmaril.Logic.Isabelle.Logics.LK0.Presentation.Thms

/-! # Reading a finite multiple-conclusion sequent as one first-order assertion -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.Native

variable {k : ℕ}

/-- The empty side represents truth on the left and falsity on the right. -/
def assertion (h e : List (Formula k)) : Formula k :=
  .imp (h.foldr Expr.conj (ops k).top) (e.foldr Expr.disj .bot)

def readSequent (h e : List (Formula k)) (ho : ordinary (assertion h e)) :
    Consequence.FirstOrder.ND.Seq signature :=
  ⟨k, [], FOL.Formula.toUFOL (read (assertion h e) ho)⟩

/-- Two external judgments about the same nullary predicate. -/
def atZero : Consequence.FirstOrder.ND.Seq signature := ⟨0, [], .rel 0 Fin.elim0⟩
def atOne : Consequence.FirstOrder.ND.Seq signature := ⟨1, [], atZero.goal.shift⟩

end Silmaril.Logic.Isabelle.Logics.LK0.Native
