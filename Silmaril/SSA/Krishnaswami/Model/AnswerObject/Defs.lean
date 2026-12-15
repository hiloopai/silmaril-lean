module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/AnswerObject.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Why the answer object is free (proofs.md §8.11)

The label fragment cannot be interpreted in the category of algebras itself with an arbitrary
algebra `R` as the answer object so as to give the monad `T`.  The check in proofs.md is for the
list monad, whose algebras are monoids: the comparison would send the list `[a, b]` over
`A = {a, b}` to the map `e : R^A → R` with `e(k) = k(a) k(b)`, and that map is not a monoid
homomorphism when `R` is not commutative.

Here `A` is `Bool` (with `a = false`, `b = true`) and `R` is the monoid of lists of booleans
under concatenation.
-/

@[expose] public section

namespace SSA

/-- The map `e(k) = k(a) k(b)` of proofs.md §8.11, for a monoid `R` and `A = Bool`. -/
def evalBoth {R : Type} [Mul R] (k : Bool → R) : R := k false * k true

end SSA
