module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Attr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The simp set `tmnorm` (support for the term model of λ_iter, proofs.md: completeness)

`simp only [tmnorm]` pushes renamings, substitutions and instantiations through the term formers
of λ_iter, down to the variables.  It proves identities of terms, never provable equalities.
The lemmas are tagged in `SSA/Complete/Inst.lean`.
-/

@[expose] public section

/-- Identities of terms of λ_iter that compute renamings, substitutions and instantiations. -/
register_simp_attr tmnorm

/-- The descriptions of the maps of the syntactic category and of the operations of the term
model as classes of terms (`SSA/Complete/SynCat.lean`, `SSA/Complete/TermModel.lean`). -/
register_simp_attr synmk
