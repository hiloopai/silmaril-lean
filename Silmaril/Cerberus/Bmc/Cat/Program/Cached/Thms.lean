module

public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.Program.Cached.Correctness

public section

namespace Silmaril.Cerberus.Bmc.Cat.Cached

/-- Materialization preserves the name-resolution result and every matrix. -/
theorem evalBindings_eq {n : Nat} (η : Env n) (p : Program) : evalBindings η p = p.evalBindings η :=
  Proofs.Cerberus.Bmc.Cat.Cached.evalBindings_eq η p

/-- Materialization preserves the ordered ordinary verdicts and errors. -/
theorem evalChecks_eq {n : Nat} (η : Env n) (p : Program) : evalChecks η p = p.evalChecks η :=
  Proofs.Cerberus.Bmc.Cat.Cached.evalChecks_eq η p

/-- Equality of the full report, including labels, ordered UB observations,
outputs, `hb`, and every error, not merely successful ordinary checks. -/
theorem run_eq {n : Nat} (η : Env n) (p : Program) : run η p = p.run η :=
  Proofs.Cerberus.Bmc.Cat.Cached.run_eq η p

end Silmaril.Cerberus.Bmc.Cat.Cached
