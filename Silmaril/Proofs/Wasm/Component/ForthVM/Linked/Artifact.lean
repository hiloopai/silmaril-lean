module

public import Silmaril.Wasm.Component.ForthVM.Linked.Artifact
public import Silmaril.Wasm.Component.ForthVM.Linked.Defs
public import Silmaril.Wasm.Component.ForthVM.Linked.Emit
public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
import Silmaril.Wasm.Component.Binary.Thms
import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # The typed module import, wiring, and canonical lift in the published binary -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked.Proofs
open Component Component.Conformance Component.Reference Execution

set_option maxRecDepth 8000 in
theorem encoded : Component.Binary.encode ast = some artifact := by kernel_rfl

theorem decoded : decodeRef artifact = .ok component := by
  rw [decodeRef, Component.Binary.parse_encode encoded]
  simp only [toRef, ast, ToRef.ast, ToRef.sections, ToRef.section_, ToRef.coreModule,
    ForthLinked.decode_eq]
  rfl

set_option maxRecDepth 20000 in
theorem validated : check? Features.p2 component = .ok signature := by kernel_rfl

end Silmaril.Wasm.ForthVMComponent.Linked.Proofs
