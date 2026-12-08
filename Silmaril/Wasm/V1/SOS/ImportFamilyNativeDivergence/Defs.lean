module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Thms
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Thms
public import Silmaril.Wasm.Behaviour.Semantics.V1
public import Silmaril.Wasm.V1.Execution.Inversion
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence
open ImportFamily ImportFamilyTransport

/-- Independent D lifting at EVERY SAME already-selected actual native endpoint/head/store. -/
def DLift {k : Nat} (src : NativeHost k) (R : CoreReplies k)
    (D : Fin k → Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p cs, History R hk schedule (i :: remaining) p cs →
  ∀ ns, NativeHistory src hk schedule (i :: remaining) p ns → StoreRel ns cs → D i cs → src i ns [] .diverged

def ReachedNativeD {k : Nat} (src : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∃ i remaining p s, NativeHistory src hk schedule (i :: remaining) p s ∧ src i s [] .diverged

def nativeParked {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : NativeStore k) :=
  nativeWrap s (V1.Execution.values p ++ .invoke (address i) :: nativeCalls hk remaining)

def runtimeDHost {k : Nat} {Code : Type} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code (Fin k) :=
  fun i s args out => runtimeHost reply i s args out ∨ (args = [] ∧ out = .diverged ∧ D i s.globals.length)
/-- Concrete callback post-store names, not evaluators or assumed executions. -/
def nativeFirst := nativeBump (⟨0, by decide⟩ : Fin 3) (prepared threeBound mixed).store
def nativeSecond := nativeBump (⟨2, by decide⟩ : Fin 3) nativeFirst
def nativeTrap := nativeBump (⟨1, by decide⟩ : Fin 3) nativeSecond
def nativeFinal := nativeBump (⟨0, by decide⟩ : Fin 3) nativeTrap
def atOneTwo {k : Nat} (i : Fin k) (n : Nat) : Prop := i.val = 1 ∧ n = 2
def absentRuntime {k : Nat} {Code : Type} : Silmaril.Wasm.Execution.Runtime.HostSemantics Code (Fin k) := fun _ _ _ _ => False
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence
