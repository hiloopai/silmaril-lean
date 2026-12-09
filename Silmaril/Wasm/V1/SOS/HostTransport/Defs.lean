module
public import Silmaril.Wasm.V1.SOS.Success.Thms
public import Silmaril.Wasm.V1.SOS.HostStart.Thms
public import Silmaril.Wasm.Execution.Core.InversionHost.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.HostTransport
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := Silmaril.Wasm.Execution.Runtime.Result

/-- An exact outcome policy, not merely an asymmetric compatibility hypothesis. -/
def runtimeHost {I : Type} (R : NativeResult → Prop) (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics I Unit := fun _ s args out =>
  args = [] ∧ match out with
  | .returned after r => after = s ∧ R r
  | .diverged => D

def coreHost (R : NativeResult → Prop) (D : Prop) : HostSemantics Unit := fun _ s args out =>
  args = [] ∧ match out with
  | .returned after r => after = s ∧ ∃ q, R q ∧ r = q.toCore
  | .diverged => D

/-- The same imported host function can occur in an extended allocated store. -/
def hostFunction : FuncInst Unit := ⟨V1.FuncType.toDefType ⟨[], []⟩, {}, .host ()⟩
def callout (s : Store Unit) (f : Frame) : Config Unit :=
  ⟨s, f, [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
def resultAt (s : Store Unit) (f : Frame) (r : Result) : Config Unit := ⟨s, f, r.toAdmin⟩

/-- The input store genuinely contains the supplied imported host, at address zero. -/
def nativeStore : V1.Execution.Store Unit := { funcs := [.host ⟨[], []⟩ ()] }
def limeStore : Silmaril.Wasm.Lime1.Execution.Store Unit := nativeStore.mapCode V1.Func.toLime
def coreStore : Store Unit := limeStore.toCore

def source : Silmaril.Wasm.Module := HostStart.sourceModule.toLime.toCore
def frame : Frame := (HostStart.instanceFor ⟨0⟩).toCore |> fun mi => ⟨[], mi⟩
def entry : Config Unit := ⟨coreStore, frame, [.plain (.call ⟨0⟩)]⟩
def parked : Config Unit := ⟨coreStore, frame,
  [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
def finished (r : Result) : Config Unit := ⟨coreStore, frame, r.toAdmin⟩
end Silmaril.Wasm.V1.SOS.HostTransport
