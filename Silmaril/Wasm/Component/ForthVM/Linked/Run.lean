module

public import Silmaril.Wasm.Component.ForthVM.Linked.Emit
public import Silmaril.Wasm.Component.ForthVM.Run

/-! # Supply a Core module to the stock component driver -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Linked

/-- Decode the provider separately. The component driver instantiates both
modules and invokes the canonical lift. Each call starts a fresh instance. -/
def run (dict : ByteArray) (code input : BitVec 32) (fuel : Nat := 20000) :
    Option Component.CallOutcome := do
  let provider ← Binary.Core.decode? dict
  call? bytes code input fuel [("dict", .coreModule provider)]

end Silmaril.Wasm.ForthVMComponent.Linked
