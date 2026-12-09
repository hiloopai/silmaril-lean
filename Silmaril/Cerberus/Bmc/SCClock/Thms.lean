module

public import Silmaril.Cerberus.Bmc.SCClock.Defs
import Silmaril.Proofs.Cerberus.Bmc.SCClock.Completion

public section

namespace Silmaril.Cerberus.Bmc.SCClock

variable {n : Nat}

/-- A finite completion exists exactly when the pinned, active C Seq_cst clocks
are already distinct. Inactive and non-Seq_cst clocks are preserved as well. -/
theorem exists_iff (event : Fin n → ConcreteRC11.Event) (active keep : Fin n → Bool)
    (prior : Fin n → Int) :
    (∃ clock, Valid event active clock ∧
      ∀ a, eligible event active a = false ∨ keep a = true → clock a = prior a) ↔
      DistinctOn (fun a => eligible event active a && keep a) prior :=
  Proofs.Cerberus.Bmc.SCClock.exists_iff event active keep prior

end Silmaril.Cerberus.Bmc.SCClock
