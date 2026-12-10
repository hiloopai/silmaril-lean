module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed

variable (v : Signed) (b : Bool)

/-- From Dynamics.initial, execute driver startup, create and initialize the
caller object, dispatch the installed reader and bind its Boolean literal.
The concrete entry slot agrees with the parameter row of the inner body. -/
theorem enter : ∃ s ls env m, Entered v b s ls env m :=
  Proofs.enter v b

/-- For each pair of literals, a closed Core program reaches the guarded
read's result under the actual caller frames. Its suffix contributes exactly
one Load on true and no memory label on false. This stops before return. -/
theorem execute : ∃ s ls env m, Execution v b s ls env m :=
  Proofs.execute v b

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed
