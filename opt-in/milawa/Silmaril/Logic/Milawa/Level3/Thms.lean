module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Level3

public section

namespace Silmaril.Milawa.Level3

theorem derivable {ctx : Context} {dag : Level2.Dag} {formulas : List Formula}
    (accepted : check ctx dag = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f :=
  Proofs.derivable accepted

end Silmaril.Milawa.Level3
