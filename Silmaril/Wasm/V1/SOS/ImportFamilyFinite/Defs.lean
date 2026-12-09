module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite
open Silmaril.Wasm.Execution.Core
open ImportFamily

/-- One cardinal-independent decomposition, including the real admission entry. -/
inductive Control (k : Nat) where
  | entry | invocation
  | body (remaining : List (Fin k)) (part : Values) (s : Store (Fin k))
  | parked (i : Fin k) (remaining : List (Fin k)) (part : Values) (s : Store (Fin k))
  | trapped (w : List Val) (tail : List Admin) (s : Store (Fin k))
  | frame (s : Store (Fin k)) (r : NativeResult)
  | done (s : Store (Fin k)) (r : NativeResult)

def parked {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) (part : Values) (s : Store (Fin k)) : Config (Fin k) :=
  wrap s (vals (CallSchedule.coreValues part) ++ ([.ref (.func i.val), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ calls hk remaining))
def trapped {k : Nat} (w : List Val) (tail : List Admin) (s : Store (Fin k)) : Config (Fin k) := wrap s (vals w ++ .trap :: tail)
def config {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : Control k → Config (Fin k)
  | .entry => entry hk schedule
  | .invocation => invocation hk schedule
  | .body remaining part s => body hk remaining part s
  | .parked i remaining part s => parked hk i remaining part s
  | .trapped w tail s => trapped w tail s
  | .frame s r => resultFrame s r
  | .done s r => done s r

def Admitted {k : Nat} (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) : Control k → Prop
  | .entry | .invocation => True
  | .body remaining part s => History R hk schedule remaining part s
  | .parked i remaining part s => History R hk schedule (i :: remaining) part s
  | .trapped _ _ s => Outcome R schedule (store hk schedule) s .trap
  | .frame s r => Outcome R schedule (store hk schedule) s r
  | .done s r => Outcome R schedule (store hk schedule) s r ∧ CallerStart.VoidResult r

/-- No response is a genuine prepared blocking policy, not a trap/failure. -/
def absentHost (k : Nat) : HostSemantics (Fin k) := fun _ _ _ _ => False
def absentReplies (k : Nat) : CoreReplies k := fun _ _ _ _ => False
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite
