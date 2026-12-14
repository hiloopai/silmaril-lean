module

public import Silmaril.Data.IncludeBytes

/-! # Binary supplied to the Component Model linker -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Linked

def artifact : ByteArray :=
  include_bytes "../../../../../examples/wasm-demos/forth-vm-component/linked.wasm"

end Silmaril.Wasm.ForthVMComponent.Linked
