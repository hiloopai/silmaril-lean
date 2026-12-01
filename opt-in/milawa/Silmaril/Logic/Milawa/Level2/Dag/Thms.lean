module

public import Silmaril.Logic.Milawa.Level2.Dag.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Level2Dag

public section

namespace Silmaril.Milawa.Level2

/-- Premise slots require derivations in the same context as the graph. -/
theorem Dag.derivableFrom {ctx : Context} {inputs : Array Formula} {dag : Dag}
    {formulas : List Formula} (valid : ∀ f ∈ inputs.toList, BaselineDerivable ctx f)
    (accepted : dag.checkFrom ctx inputs = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.dag_from_derivable valid accepted

/-- Every returned root has a checked baseline witness in the exact graph context. -/
theorem Dag.derivable {ctx : Context} {dag : Dag} {formulas : List Formula}
    (accepted : dag.check ctx = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.dag_derivable accepted

end Silmaril.Milawa.Level2
