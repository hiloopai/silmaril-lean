module

/-!
# Extending a strict order by one pair

Generic definitions for extending a strict order `r` on `α` by a pair `(a, b)`, as in
the one-step extension argument of Kavanagh and Brookes, *A Denotational Semantics
for SPARC TSO* (arXiv:1711.00931v4), Prop. 2.4.

* `addPair r a b` is the transitive closure of `r ∪ {(a, b)}`, in closed form:
  `x` is related to `y` when `r x y`, or when `x` lies weakly below `a` and `b` lies
  weakly below `y`. `Thms.lean` proves that it is that transitive closure whenever
  `r` is transitive, and that it is a strict order when `b` does not lie weakly
  below `a`.
* `Total r` says that `r` relates every two distinct elements.
-/

@[expose] public section

namespace Silmaril.Semantics.StrictOrderExtension

universe u

variable {α : Type u}

/-- The one-pair extension `<_ab` of `r`: the transitive closure of `r ∪ {(a, b)}`
(when `r` is transitive), in closed form. -/
def addPair (r : α → α → Prop) (a b : α) (x y : α) : Prop :=
  r x y ∨ ((x = a ∨ r x a) ∧ (b = y ∨ r b y))

/-- `r` relates every two distinct elements, one way or the other. -/
def Total (r : α → α → Prop) : Prop := ∀ x y, x ≠ y → r x y ∨ r y x

end Silmaril.Semantics.StrictOrderExtension
