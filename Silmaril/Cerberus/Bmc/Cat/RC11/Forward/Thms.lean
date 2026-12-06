module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Defs
import Silmaril.Proofs.Cerberus.Bmc.Cat.RC11.Forward

public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

/-- Forward primitive edges and the raw RF/co rank law yield forward named
relations; without active SC or synchronization the actual checks all pass. -/
theorem acceptsForward {n : Nat} {η : Env n} (h : ForwardInputs η) :
    program.evalChecks η = .ok [true,true,true,true,true] := acceptsForwardProof h

end Silmaril.Cerberus.Bmc.Cat.RC11
