module

public import Silmaril.Logic.Hoare.Fragment.Category
public import Silmaril.Logic.Hoare.Fragment.Exits

/-!
# Hoare logic for indexed fragments

`Algebra` gives raw sequencing. `Lawful` gives a category up to
semantic equivalence. `Rules` and `IdentityRules` are capabilities
of a typed Hoare logic. A compositional `Interpretation` proves
these rules and exact sequencing laws for both predicate transformers.
`Kernel.wrong_exit` shows why checking fallthrough alone is unsound.

See `docs/ssa/hoare-fragment.md` for client code, model assumptions
and the distinction between fragment and function contracts.
-/
