module
public import Silmaril.Wasm.V1.SOS.CallSchedule.Thms
public import Silmaril.Wasm.V1.SOS.CallNative.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
abbrev Values := CallSchedule.Values
abbrev NativeResult := CallSchedule.NativeResult
abbrev NativeStore := V1.Execution.Store Bool
abbrev NativeHost := V1.Execution.HostSemantics Bool
def address (b : Bool) : FuncAddr := if b then ⟨1⟩ else ⟨0⟩
def frame : Frame := ⟨[], CallSchedule.moduleInstance⟩
def wrap (s : NativeStore) (code : List Admin) : Config Bool := ⟨s, frame, [.frame 0 frame [.label 0 [] code]]⟩
def calls (schedule : List Bool) : List Admin := schedule.map (fun b => .source (.call (CallSchedule.index b)))
def body (remaining : List Bool) (p : Values) (s : NativeStore) : Config Bool := wrap s (values p ++ calls remaining)
def resultFrame (s : NativeStore) (r : NativeResult) : Config Bool := ⟨s, frame, [.frame 0 frame (result r)]⟩
def done (s : NativeStore) (r : NativeResult) : Config Bool := ⟨s, frame, result r⟩
inductive Segment (host : NativeHost) (remaining₀ : List Bool) (p₀ : Values) (s₀ : NativeStore) :
    List Bool → Values → NativeStore → Prop where
  | initial : Segment host remaining₀ p₀ s₀ remaining₀ p₀ s₀
  | values {b : Bool} {remaining : List Bool} {p q : Values} {s t : NativeStore}
      (prior : Segment host remaining₀ p₀ s₀ (b :: remaining) p s)
      (reply : host b s [] (.returned t (.values q))) :
      Segment host remaining₀ p₀ s₀ remaining (p ++ q) t
abbrev History (host : NativeHost) (schedule : List Bool) := Segment host schedule [] (CallSchedule.prepared schedule).store
def Lookup (host : NativeHost) (schedule : List Bool) : Prop :=
  ∀ b remaining p s, History host schedule (b :: remaining) p s → s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)
def LookupAfter (host : NativeHost) (schedule : List Bool) : Prop :=
  ∀ b next remaining p s q t, History host schedule (b :: next :: remaining) p s →
    host b s [] (.returned t (.values q)) → t.funcs[(address next).value]? = some (.host ⟨[], []⟩ next)
inductive Outcome (host : NativeHost) (schedule : List Bool) : NativeStore → NativeResult → Prop where
  | values {p : Values} {t : NativeStore} (history : History host schedule [] p t) : Outcome host schedule t (.values p)
  | trap {b : Bool} {remaining : List Bool} {p : Values} {s t : NativeStore}
      (history : History host schedule (b :: remaining) p s) (reply : host b s [] (.returned t .trap)) : Outcome host schedule t .trap

def StoreRel (ns : NativeStore) (cs : Silmaril.Wasm.Execution.Core.Store Bool) : Prop :=
  Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase cs = (ns.mapCode V1.Func.toLime).toCore
/-- Reverse adequacy extends EVERY already-chosen related native history at the SAME head/token/store.
No execution/termination field, and no converse inferred from forward compatibility. -/
def ReplyLift (src : NativeHost) (R : CallSchedule.Replies) (schedule : List Bool) : Prop :=
  ∀ b remaining p cs, CallSchedule.History R schedule (b :: remaining) p cs →
    ∀ ns, History src schedule (b :: remaining) p ns → StoreRel ns cs →
    ∀ r ct, R b cs r ct → ∃ nt, src b ns [] (.returned nt r) ∧ StoreRel nt ct

def global (b : Bool) : Silmaril.Wasm.Execution.Runtime.GlobalInst :=
  if b then ⟨.int .i32 17, .var⟩ else HostMutation.global
def bump {Code : Type} (b : Bool) (s : Silmaril.Wasm.Execution.Runtime.Store Code Bool) :
    Silmaril.Wasm.Execution.Runtime.Store Code Bool := {s with globals := s.globals ++ [global b]}
def runtimeHost {Code : Type} (reply : Bool → Nat → NativeResult) : Silmaril.Wasm.Execution.Runtime.HostSemantics Code Bool :=
  fun b s args out => args = [] ∧ out = .returned (bump b s) (reply b s.globals.length)
def coreReply (reply : Bool → Nat → NativeResult) (b : Bool) (s : Silmaril.Wasm.Execution.Core.Store Bool) := reply b s.globals.length
def coreReplies (reply : Bool → Nat → NativeResult) := CallSchedule.updatingReplies (coreReply reply)
def coreHost (reply : Bool → Nat → NativeResult) := CallSchedule.updatingHost (coreReply reply)
def emptyReply (_ : Bool) (_ : Nat) : NativeResult := .values []
def wordReply (b : Bool) (k : Nat) : NativeResult := .values [.int .i32 (BitVec.ofNat 32 ((if b then 100 else 7) + k))]
def rightTrapReply (b : Bool) (k : Nat) : NativeResult := if b && k == 1 then .trap else wordReply b k
end Silmaril.Wasm.V1.SOS.NativeSchedule
