module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAttr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The simp sets of the syntactic metatheory (notes/concurrent/theorems.md 6.1)

* `csubst`: how a substitution of values goes through the formers of assertions, of label types,
  of formulas and of effects.  The cases of (S3) are normalised with it.
-/

@[expose] public section

/-- How a substitution of values goes through the formers of assertions, label types, formulas
and effects. -/
register_simp_attr csubst
