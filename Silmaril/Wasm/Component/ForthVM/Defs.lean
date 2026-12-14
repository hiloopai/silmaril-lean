module

public import Silmaril.Wasm.Component.ForthVM.Wrapper.Emit
public import Silmaril.Wasm.Execution.ForthVM.Bytes

/-! # Forth interpreter as a standalone Wasm component -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent

/-- The checked encoder succeeds for this module. See `encode_eq`.
Only the fixed interpreter is embedded. Program and input arrive at call time. -/
def bytes : ByteArray := (Wrapper.encode? Execution.ForthVM.bytes).getD .empty

end Silmaril.Wasm.ForthVMComponent
