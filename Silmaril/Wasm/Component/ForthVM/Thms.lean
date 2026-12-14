module

public import Silmaril.Wasm.Component.ForthVM.Artifact
public import Silmaril.Wasm.Component.ForthVM.Defs
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Thms
public import Silmaril.Wasm.Component.Reference.Thms
public import Silmaril.Wasm.Execution.ForthVM.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Artifact

/-! # From the distributed component binary to Forth execution -/

public section
namespace Silmaril.Wasm.ForthVMComponent
open Component Component.Reference Execution

theorem encode_eq : Wrapper.encode? ForthVM.bytes = some artifact := Proofs.encoded

/-- Rebuilding from the Core bytes reproduces the file byte for byte. -/
theorem bytes_eq : bytes = artifact := by rw [bytes, encode_eq]; rfl

theorem decode_eq : Conformance.decodeRef artifact = .ok component :=
  Wrapper.decode ForthVM.decode_eq encode_eq

theorem validate_eq : check? Features.p2 component = .ok Wrapper.signature :=
  Proofs.validated

/-- Validation includes the embedded Core module and the type of its canonical lift. -/
theorem valid : Valid Features.p2 component Wrapper.signature :=
  check?_sound validate_eq

theorem isInst : (Wrapper.simple ForthVM.module).mod.IsInst ForthVM.scalar :=
  ⟨⟨_, ForthVM.isInstance⟩, rfl, rfl⟩

end Silmaril.Wasm.ForthVMComponent
