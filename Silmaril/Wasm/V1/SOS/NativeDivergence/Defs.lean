module
public import Silmaril.Wasm.V1.SOS.CallNative.Thms
public import Silmaril.Wasm.V1.SOS.CallDivergence.Thms
public import Silmaril.Wasm.Behaviour.Semantics.V1
public import Silmaril.Wasm.V1.Execution.Inversion
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence
open CallNative
/-- Reverse D adequacy at the SAME already-chosen native history endpoint.
Returned-outcome ReplyLift and forward compatibility do not imply this. -/
def DLift (src : NativeHost) (R : CallSequence.Replies)
    (D : Silmaril.Wasm.Execution.Core.Store Unit → Prop) (n : Nat) : Prop :=
  ∀ k p cs, CallSequence.History R n (k+1) p cs →
  ∀ ns, History src n (k+1) p ns → CallerPolicy.StoreRel ns cs →
  D cs → src () ns [] .diverged

def ReachedNativeD (src : NativeHost) (n : Nat) : Prop :=
  ∃ k p s, History src n (k+1) p s ∧ src () s [] .diverged

def runtimeHost {Code : Type} (reply : Nat → NativeResult) (D : Nat → Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code Unit :=
  fun h s args out => CallNative.runtimeHost reply h s args out ∨
    (args = [] ∧ out = .diverged ∧ D s.globals.length)
def coreHost (reply : Nat → NativeResult) (D : Nat → Prop) :=
  CallDivergence.updatingDHost (fun s => reply s.globals.length) (fun s => D s.globals.length)
end Silmaril.Wasm.V1.SOS.NativeDivergence
