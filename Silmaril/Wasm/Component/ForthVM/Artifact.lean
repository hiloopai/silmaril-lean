module

public import Silmaril.Data.IncludeBytes
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Defs
public import Silmaril.Wasm.Execution.ForthVM.Defs

/-! # The published standalone Wasm component -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent

/-- Imported from the runnable binary at elaboration time. -/
def artifact : ByteArray := include_bytes "../../../../examples/wasm-demos/forth-vm-component/forth.wasm"

/-- The reference syntax of the closed interpreter. -/
def component : Component.Reference.Core3Component :=
  (Wrapper.simple Execution.ForthVM.module).toRef

end Silmaril.Wasm.ForthVMComponent
