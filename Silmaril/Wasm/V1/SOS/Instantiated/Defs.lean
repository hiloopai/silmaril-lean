module
public import Silmaril.Wasm.V1.SOS.Termination.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Instantiated
open Silmaril.Wasm.Execution.Core

def source (n : Nat) : Silmaril.Wasm.Module := (TrapStart.sourceModule n).toLime.toCore

/-- The actual Core instantiation program starts with a module-index call, before invocation. -/
def entry (H : Type) (n : Nat) : Config H :=
  ⟨(Reflection.entry H n).store, (Reflection.entry H n).frame, [.plain (.call ⟨0⟩)]⟩

end Silmaril.Wasm.V1.SOS.Instantiated
