module

public import Silmaril.Logic.Milawa.Builders.Defs
import Silmaril.Proofs.Logic.Milawa.Builders.Prop

public section

namespace Silmaril.Milawa.Builders

theorem Disjunction.ofList_formula (head : Formula) (tail : List Formula) :
    (Disjunction.ofList head tail).formula = Level1.disjoin head tail :=
  Proofs.disjunctionOfListFormula head tail

theorem Disjunction.ofList_leaves (head : Formula) (tail : List Formula) :
    (Disjunction.ofList head tail).leaves = head :: tail :=
  Proofs.disjunctionOfListLeaves head tail

/-- Derive a regrouped or weakened disjunction in the same Level 1 context.
Leaf membership permits permutation and contraction. The target's grouping
and right-associated list boundaries are retained in the conclusion. -/
theorem Disjunction.deriveOfSubset {ctx : Context} (source target : Disjunction)
    (d : Level1.Derives ctx source.formula)
    (subset : ∀ f ∈ source.leaves, f ∈ target.leaves)
    (targetWf : ∀ f ∈ target.leaves, FormulaOK ctx f) :
    Level1.Derives ctx target.formula :=
  Proofs.deriveDisjunctionOfSubset source target d subset targetWf

theorem Disjunction.deriveOfSameLeaves {ctx : Context} (source target : Disjunction)
    (d : Level1.Derives ctx source.formula)
    (same : ∀ f, f ∈ source.leaves ↔ f ∈ target.leaves) : Level1.Derives ctx target.formula :=
  Proofs.deriveDisjunctionOfSameLeaves source target d same

end Silmaril.Milawa.Builders
