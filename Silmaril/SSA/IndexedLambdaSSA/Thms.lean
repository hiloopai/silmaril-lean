module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Signatures
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Exact
public import Silmaril.SSA.IndexedLambdaSSA.Layout.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Substitution
public import Silmaril.SSA.IndexedLambdaSSA.SCF.Validation

/-!
# Indexed and mixed λSSA and LetIter

New constructions for the existing Isotope calculi following **Jad Ghalayini
and Neel Krishnaswami**, *The Denotational Semantics of SSA*, and **Neel
Krishnaswami**, *λ_SSA, ordinary SSA, and the label calculus*.

See `docs/projects/compilers/indexed-lambda-ssa.md` for the source
correspondence, the two quotient relations and the scope of the SCF checks.
-/
