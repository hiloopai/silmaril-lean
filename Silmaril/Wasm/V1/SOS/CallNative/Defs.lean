module
public import Silmaril.Wasm.V1.SOS.CallSequence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallNative
open Silmaril.Wasm.Execution.Runtime
abbrev NativeStore := Silmaril.Wasm.V1.Execution.Store Unit
abbrev NativeHost := Silmaril.Wasm.V1.Execution.HostSemantics Unit
abbrev Values := List Value
abbrev NativeResult := Result
abbrev frame := CallerStart.outer HostTransport.nativeStore ⟨0⟩
abbrev wrap (s : NativeStore) (code : List V1.Execution.Admin) : V1.Execution.Config Unit :=
  ⟨s, frame, [.frame 0 frame [.label 0 [] code]]⟩
def calls (n : Nat) : List V1.Execution.Admin := List.replicate n (.source (.call ⟨0⟩))
def body (k : Nat) (p : Values) (s : NativeStore) := wrap s (V1.Execution.values p ++ calls k)
def parked (k : Nat) (p : Values) (s : NativeStore) :=
  wrap s (V1.Execution.values p ++ .invoke ⟨0⟩ :: calls k)

/-- Logical successful reply history, not assumed execution. Lookup is separate. -/
inductive Segment (host : NativeHost) (k₀ : Nat) (p₀ : Values) (s₀ : NativeStore) :
    Nat → Values → NativeStore → Prop where
  | initial : Segment host k₀ p₀ s₀ k₀ p₀ s₀
  | values {k : Nat} {p q : Values} {s t : NativeStore}
      (prior : Segment host k₀ p₀ s₀ (k+1) p s)
      (reply : host () s [] (.returned t (.values q))) :
      Segment host k₀ p₀ s₀ k (p++q) t
abbrev History (host : NativeHost) (n : Nat) := Segment host n [] (CallSequence.prepared n).store

def Lookup (host : NativeHost) (n : Nat) : Prop :=
  ∀ k p s, History host n (k+1) p s → s.funcs[0]? = some (.host ⟨[], []⟩ ())
def LookupAfter (host : NativeHost) (n : Nat) : Prop :=
  ∀ k p s q t, History host n (k+1) p s → host () s [] (.returned t (.values q)) →
    0 < k → t.funcs[0]? = some (.host ⟨[], []⟩ ())
inductive Outcome (host : NativeHost) (n : Nat) : NativeStore → NativeResult → Prop where
  | values {p : Values} {t : NativeStore} (history : History host n 0 p t) : Outcome host n t (.values p)
  | trap {k : Nat} {p : Values} {s t : NativeStore}
      (history : History host n (k+1) p s) (reply : host () s [] (.returned t .trap)) :
      Outcome host n t .trap

/-- Reverse outcome adequacy at consistent reached pairs; this is NOT compatibility. -/
def ReplyLift (host : NativeHost) (R : CallSequence.Replies) (n : Nat) : Prop :=
  ∀ k p cs, CallSequence.History R n (k+1) p cs →
  ∀ ns, History host n (k+1) p ns → CallerPolicy.StoreRel ns cs →
  ∀ r ct, R cs r ct → ∃ nt, host () ns [] (.returned nt r) ∧ CallerPolicy.StoreRel nt ct
/-- A genuine code-polymorphic callback; observes current global count, appends fresh global9. -/
def bump {Code : Type} (s : Silmaril.Wasm.Execution.Runtime.Store Code Unit) :=
  {s with globals := s.globals ++ [HostMutation.global]}
def runtimeHost {Code : Type} (reply : Nat → NativeResult) : HostSemantics Code Unit :=
  fun _ s args out => args = [] ∧ out = .returned (bump s) (reply s.globals.length)
def coreHost (reply : Nat → NativeResult) := CallSequence.updatingHost (fun s => reply s.globals.length)
def coreReplies (reply : Nat → NativeResult) := CallSequence.updatingReplies (fun s => reply s.globals.length)
def emptyReply (_ : Nat) : NativeResult := .values []
def wordReply (k : Nat) : NativeResult := .values [.int .i32 (BitVec.ofNat 32 (7 + k))]
def thirdTrapReply (k : Nat) : NativeResult := if k = 2 then .trap else wordReply k
end Silmaril.Wasm.V1.SOS.CallNative
