module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Installed

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
open Core Reals Indreln.Binders
variable {t ss} {d : Standard.Linked t ss} (p : Compositions d)

private theorem ordinary {a k} {u : Source.Expr d a} (x : Ordinary d k u) :
    Reals.source d (global x.sym) = Reals.source d u := by
  rw [← source_unfold d Reals.retain (global x.sym)]
  exact congrFun ((matches? d _ u).get x.checked |>.down _ _) Fin.elim0

public theorem realFraction (f : Int → Int → ℝ) (h : Operation.realFraction.Law (t == .isabelle) f) :
    f = Reals.source d (global p.frac.sym) := by
  rw [ordinary p.frac]
  funext a b
  change f a b = Reals.source d p.div.term (Reals.source d p.int.term a) (Reals.source d p.int.term b)
  rw [p.div.eq, p.int.eq]
  exact h a b

public theorem integerRoot (f : Int → Int) (h : Operation.integerRoot.Law (t == .isabelle) f) :
    f = Reals.source d (global p.root.sym) := by
  rw [ordinary p.root]
  funext a
  change f a = Reals.source d p.floor.term (Reals.source d p.sqrt.term (Reals.source d p.int.term a))
  rw [p.floor.eq, p.sqrt.eq, p.int.eq]
  exact (h a).trans (Reals.integerRoot_eq _ a).symm

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Proofs
