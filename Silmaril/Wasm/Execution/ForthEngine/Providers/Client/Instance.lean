module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Client.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance

/-! # Representation of a stateless arithmetic dictionary -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Client

variable {H : Type}

def view (_ : Core.Store H) : Unit := ()

/-- Other functions may be allocated after the provider and mutable
resources of the shared store may change. -/
def inv (sx : Signedness) (base : Nat) (s : Core.Store H) : Prop := Installed sx s base

end Silmaril.Wasm.Execution.ForthEngine.Providers.Client
