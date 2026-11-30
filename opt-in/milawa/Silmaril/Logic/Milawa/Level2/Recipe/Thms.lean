module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs
import Silmaril.Proofs.Logic.Milawa.Level2Recipe

public section

namespace Silmaril.Milawa.Level2

/-- A checked symbolic recipe has the original conclusion under the exact
concrete source match. Premises supply their checked arities in the same table. -/
theorem certified_recipe {ctx : Context} {rule : Rule} (valid : rule.HasRecipe)
    {result : Formula} {inputs : List Formula} {extra : Option Substitution}
    {bs : Bindings} {arity : String → Nat → Bool}
    (matched : rule.matchStepWithArity arity result inputs extra = some bs)
    (wellFormed : inputs.all (Formula.wellFormed arity) = true) :
    rule.recipe.checkConclusion ctx arity bs inputs = some result :=
  Proofs.certified_recipe valid matched wellFormed

end Silmaril.Milawa.Level2
