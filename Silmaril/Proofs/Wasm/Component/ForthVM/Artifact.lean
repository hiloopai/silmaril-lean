module

public import Silmaril.Wasm.Component.ForthVM.Artifact
public import Silmaril.Wasm.Component.ForthVM.Defs
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Thms
public import Silmaril.Wasm.Execution.ForthVM.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Checking the published bytes and the complete component type -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Proofs
open Component Component.Reference Execution

set_option maxRecDepth 8000 in
theorem encoded : Wrapper.encode? ForthVM.bytes = some artifact := by kernel_rfl

set_option maxRecDepth 18000 in
theorem validated : check? Features.p2 (Wrapper.simple ForthVM.module).toRef = .ok Wrapper.signature := by
  kernel_rfl

end Silmaril.Wasm.ForthVMComponent.Proofs
