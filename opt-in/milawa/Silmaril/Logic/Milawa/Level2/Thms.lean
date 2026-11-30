module

public import Silmaril.Logic.Milawa.Level2.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Level2

public section

namespace Silmaril.Milawa.Level2

/-- A produced witness has the exact original conclusion and passes the
fixed baseline. Producing one also entails direct acceptance. -/
theorem witness_spec {ctx : Context} {appeal proof : Appeal}
    (produced : witness ctx appeal = some proof) :
    check ctx appeal = true ∧ proof.conclusion = appeal.conclusion ∧ proof.check ctx = true :=
  Proofs.witness_spec produced

theorem checked_derivable {ctx : Context} {appeal : Appeal}
    (accepted : checked ctx appeal = true) : BaselineDerivable ctx appeal.conclusion :=
  Proofs.checked_derivable accepted

/-- Every accepted Level 1 appeal survives the checked path unchanged. -/
theorem witness_of_baseline {ctx : Context} {appeal : Appeal}
    (accepted : appeal.check ctx = true) : witness ctx appeal = some appeal :=
  Proofs.witness_of_baseline accepted

end Silmaril.Milawa.Level2
