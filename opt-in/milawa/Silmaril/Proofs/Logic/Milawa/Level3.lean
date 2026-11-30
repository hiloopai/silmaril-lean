module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Logic.Milawa.Level2.Dag.Thms

public section

namespace Silmaril.Milawa.Level3.Proofs

theorem derivable {ctx : Context} {dag : Level2.Dag} {formulas : List Formula}
    (accepted : check ctx dag = some formulas) :
    ∀ f ∈ formulas, BaselineDerivable ctx f := by
  simp only [check, bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨claims, _, lowered, _, result, checked, accepted⟩ := accepted
  split at accepted
  · cases accepted
    exact Level2.Dag.derivable checked
  · contradiction

end Silmaril.Milawa.Level3.Proofs
