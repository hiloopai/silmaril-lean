module

public import Silmaril.Logic.Milawa.Level7.Blocks.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Level7.Blocks

public section

namespace Silmaril.Milawa.Level7.Blocks

/-- A successful run returns the exact ordered original roots with baseline
witnesses in the original context. The recipe reader has no proof premise. -/
theorem checked {ctx : Context} {proof : Level7.Proof} {source : Recipes}
    {values : List Formula} {blockSize : Nat} (accepted : check ctx proof source blockSize = some values) :
    proof.inherited.dag.claims = some values ∧ ∀ f ∈ values, BaselineDerivable ctx f :=
  Proofs.checked accepted

end Silmaril.Milawa.Level7.Blocks
