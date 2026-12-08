module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Thms
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Thms
public import Silmaril.Wasm.Behaviour.Semantics.V1
public import Silmaril.Wasm.V1.Execution.Inversion
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence
open NativeSchedule
/-- Reverse D adequacy at EVERY same already-chosen native history endpoint,
actual pending head/token and related actual reached store. Independent of ReplyLift. -/
def DLift (src : NativeHost) (R : CallSchedule.Replies)
    (D : Bool → Silmaril.Wasm.Execution.Core.Store Bool → Prop) (schedule : List Bool) : Prop :=
  ∀ b remaining p cs, CallSchedule.History R schedule (b :: remaining) p cs →
  ∀ ns, History src schedule (b :: remaining) p ns → StoreRel ns cs →
  D b cs → src b ns [] .diverged

def ReachedNativeD (src : NativeHost) (schedule : List Bool) : Prop :=
  ∃ b remaining p s, History src schedule (b :: remaining) p s ∧ src b s [] .diverged

def parked (b : Bool) (remaining : List Bool) (p : Values) (s : NativeStore) :=
  wrap s (V1.Execution.values p ++ .invoke (address b) :: calls remaining)

def runtimeHost {Code : Type} (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code Bool :=
  fun b s args out => NativeSchedule.runtimeHost reply b s args out ∨
    (args = [] ∧ out = .diverged ∧ D b s.globals.length)
def coreHost (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :=
  ScheduleDivergence.updatingDHost (coreReply reply) (fun b s => D b s.globals.length)
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence
