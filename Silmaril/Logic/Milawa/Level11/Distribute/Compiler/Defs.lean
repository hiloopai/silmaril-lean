module

public import Silmaril.Logic.Milawa.Level11.Distribute.Defs
public import Silmaril.Logic.Milawa.Level11.Fertilize.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Distribute

open Level1 (Appeal)

theorem environmentOfOk {ctx : Context} (ok : builderOk ctx = true) : Environment ctx :=
  let parts := Bool.and_eq_true_iff.mp ok
  let arities := Bool.and_eq_true_iff.mp parts.1
  ⟨arities.1, arities.2, Fertilize.sourceObligations_iff.mp parts.2⟩

def compileClauseWith (ctx : Context) (env : Environment ctx) (clause : Clause)
    (child : Appeal) : Option Appeal :=
  match select clause with
  | none => some child
  | some extra => do
    let [prior] ← Fertilize.compileStepWith ctx env extra [clause] [replaceClause extra clause] [child]
      | none
    some prior

def compileClausesWith (ctx : Context) (env : Environment ctx) :
    Goals → List Appeal → Option (List Appeal)
  | [], [] => some []
  | clause :: rest, child :: children => do
    let first ← compileClauseWith ctx env clause child
    let tail ← compileClausesWith ctx env rest children
    pure (first :: tail)
  | _, _ => none

/-- Compile in goal order using already checked current appeals. The arity
checks represent the two adjacent records of `tactic.skeleton-atblp`. -/
def compileStepWith (ctx : Context) (env : Environment ctx) (method : String) (extras : Object)
    (old current : GoalSpines) : BackwardStep ctx (terms old) (terms current) := fun input => do
  if sourceOk method extras old current && goalsOk ctx (terms old) && goalsOk ctx (terms current) then
    let appeals ← compileClausesWith ctx env (terms old) input.proofs
    GoalVector.check ctx (terms old) appeals
  else none

/-- Check the live builder obligations and the exact current vector, then
return a checked Level 1 vector for the original goals in the same context. -/
def compileStep (ctx : Context) (method : String) (extras : Object) (old current : GoalSpines)
    (children : List Appeal) : Option (GoalVector ctx (terms old)) :=
  if ok : builderOk ctx = true then do
    let checked ← GoalVector.check ctx (terms current) children
    compileStepWith ctx (environmentOfOk ok) method extras old current checked
  else none

end Silmaril.Milawa.Level11.Distribute
