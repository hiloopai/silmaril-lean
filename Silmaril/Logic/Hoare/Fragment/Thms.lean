module

public import Silmaril.Logic.Hoare.Fragment.Exits
public import Silmaril.Logic.Hoare.Fragment.Factor
public import Silmaril.Logic.Hoare.Fragment.Link

/-!
# Hoare logic for indexed fragments

`Algebra` gives raw sequencing. `Lawful` gives a category up to
semantic equivalence. `Rules` and `IdentityRules` are capabilities
of a typed Hoare logic. A compositional `Interpretation` proves
these rules and exact sequencing laws for both predicate transformers.
`Kernel.wrong_exit` shows why checking fallthrough alone is unsound.
`Kernel.link` explicitly connects named exits to typed handlers.
`Interpretation.refinement_factor` relates evaluation of raw syntax
to evaluation of its equivalence classes.

See `docs/ssa/hoare-fragment.md` for client code, model assumptions
and the distinction between fragment and function contracts.
-/
