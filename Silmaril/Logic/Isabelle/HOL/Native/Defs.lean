module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms

@[expose] public section

/-! # Object operations from Isabelle's HOL.thy

Use the existing HOL equality and implication interpretation. After expanding
these two primitives the shared terms implement True, All, Ex, False, Not,
disjunction and Boolean equivalence. Conjunction has a different definition.
Interpret The by selection, using its value only on unique predicates. -/

namespace Silmaril.Logic.Isabelle.HOL.Native

open HOLLight

universe u

def andTerm (p q : Tm) : Tm :=
  .all .bool (.lam .bool (.imp (.imp p.weaken (.imp q.weaken (.bvar 0))) (.bvar 0)))

def ifTerm (A : Ty) (p x y : Tm) : Tm :=
  .select A (.lam A (andTerm
    (.imp (.equal .bool p.weaken .truth) (.equal A (.bvar 0) x.weaken))
    (.imp (.equal .bool p.weaken .falsity) (.equal A (.bvar 0) y.weaken))))

noncomputable def conj (p q : Carrier.bool.{u}) : Carrier.bool.{u} :=
  Carrier.all Carrier.bool (fun r => Carrier.imp (Carrier.imp p (Carrier.imp q r)) r)

noncomputable def branches (A : Carrier.{u}) (p : Carrier.bool.{u}) (x y z : A) :
    Carrier.bool.{u} :=
  conj (Carrier.imp (Carrier.eq Carrier.bool p Carrier.truth) (Carrier.eq A z x))
    (Carrier.imp (Carrier.eq Carrier.bool p Carrier.falsity) (Carrier.eq A z y))

/-- Pure closures of the indicated rule schemes. The equality in the conclusion
of extensionality compares the eta expansions, as in HOL.thy. -/
def ext (A B : Ty) : Pure.Formula :=
  let f := Tm.app (.bvar 2) (.bvar 0)
  let g := Tm.app (.bvar 1) (.bvar 0)
  .all (.arr A B) (.all (.arr A B)
    (.imp (.all A (.trueprop (.equal B f g)))
      (.trueprop (.equal (.arr A B) (.lam A f) (.lam A g)))))

def theEqTrivial (A : Ty) : Pure.Formula :=
  .all A (.trueprop (.equal A (.select A (.lam A (.equal A (.bvar 0) (.bvar 1)))) (.bvar 0)))

def trueOrFalse : Pure.Formula :=
  .all .bool (.trueprop (.disj (.equal .bool (.bvar 0) .truth) (.equal .bool (.bvar 0) .falsity)))

/-- Eps and someI are from Hilbert_Choice.thy. -/
def someI (A : Ty) : Pure.Formula :=
  .all (.arr A .bool) (.all A
    (.imp (.trueprop (.app (.bvar 1) (.bvar 0)))
      (.trueprop (.app (.bvar 1) (.select A (.bvar 1))))))

inductive Rule : Pure.Formula → Prop where
  | ext (A B) : Rule (ext A B)
  | theEqTrivial (A) : Rule (theEqTrivial A)
  | trueOrFalse : Rule trueOrFalse
  | someI (A) : Rule (someI A)

def theory : Axioms := Isabelle.HOL.axioms ⊔ instances Rule

theorem includes : Isabelle.HOL.axioms ≤ theory := le_sup_left

end Silmaril.Logic.Isabelle.HOL.Native
