module

public import Lean
public meta import Lean

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaTag.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A tactic for the cases of an induction on rules

`rule_by_tag J`: for a goal that `induction` or `cases` on a derivation has named after a rule,
apply the rule of that name of the inductive predicate `J`.
-/

@[expose] public section

open Lean Meta Elab Tactic

/-- For a goal that `induction` on a derivation has named after a rule: apply the rule of that
name of the inductive predicate `J`. -/
elab "rule_by_tag " J:ident : tactic => do
  let tag ← (← getMainGoal).getTag
  let c := mkIdentFrom J (J.getId ++ Name.mkSimple tag.eraseMacroScopes.getString!)
  evalTactic (← `(tactic| apply $c))
