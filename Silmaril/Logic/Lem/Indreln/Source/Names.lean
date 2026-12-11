module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # Lexical names of an original inductive relation group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source

variable (rs : List Surface.Relation)

def witnessNames : List String := rs.filterMap fun r => r.witness.map (·.val)

/-- Only rules concluding a witnessed predicate introduce constructors. -/
def constructorNames (rules : List Surface.Rule) : List String :=
  rules.filterMap fun r =>
    if rs.any (fun m => m.name.val == r.relation.val && m.witness.isSome)
    then some (r.name.val ++ "_witness") else none

/-- Predicates, requested checkers and functions, then witness constructors.
Rule labels and bound variables are local to the group. -/
def valueNames (rules : List Surface.Rule) : List String :=
  let aux := rs.flatMap fun r => r.check.toList.map (·.val) ++ r.functions.map (·.1.val)
  rs.map (·.name.val) ++ aux ++ constructorNames rs rules

end Silmaril.Logic.Lem.Indreln.Source
