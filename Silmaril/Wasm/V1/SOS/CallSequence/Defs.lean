module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Thms

/-! Finite composition of actual calls in a real admitted defined void start. -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSequence
open Silmaril.Wasm.Execution.Core
abbrev Values := SequentialRaw.Values
abbrev NativeResult := SequentialRaw.NativeResult
abbrev coreValues := SequentialRaw.coreValues
abbrev frame := SequentialRaw.frame
abbrev wrap := SequentialRaw.wrap
abbrev call := SequentialRaw.call
abbrev invoke := SequentialRaw.invoke

def function (n : Nat) : V1.Func := ⟨⟨0⟩, [], List.replicate n (.call ⟨0⟩)⟩
def sourceModule (n : Nat) : V1.Module := {CallerStart.sourceModule with funcs := [function n]}
def prepared (n : Nat) : V1.Execution.Prepared Unit :=
  {CallerStart.prepared HostTransport.nativeStore ⟨0⟩ with
    store := {HostTransport.nativeStore with funcs := HostTransport.nativeStore.funcs ++
      [.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) (function n)]}}
def store (n : Nat) : Store Unit := ((prepared n).store.mapCode V1.Func.toLime).toCore
def source (n : Nat) := (sourceModule n).toLime.toCore

def entry (n : Nat) : Config Unit := ⟨store n, frame, [.plain (.call ⟨1⟩)]⟩
def invocation (n : Nat) : Config Unit :=
  ⟨store n, frame, [.ref (.func 1), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
def calls (k : Nat) : List Admin := List.replicate k call

def body (k : Nat) (p : Values) (s : Store Unit) : Config Unit := wrap s (vals (coreValues p) ++ calls k)
def parked (k : Nat) (p : Values) (s : Store Unit) : Config Unit := wrap s (vals (coreValues p) ++ (invoke ++ calls k))
def trapped (w : List Val) (tail : List Admin) (t : Store Unit) : Config Unit := wrap t (vals w ++ .trap :: tail)
def resultFrame (t : Store Unit) (r : NativeResult) : Config Unit := CallerPolicy.config (.frame t r)
def done (t : Store Unit) (r : NativeResult) : Config Unit := CallerPolicy.config (.done t r)

abbrev Replies := Store Unit → NativeResult → Store Unit → Prop

/-- Composable histories of successful replies, not an executable runner.
The beginning and ending remaining counts, prefixes and stores are explicit;
actual Core continuation/reachability is proved separately. -/
inductive Segment (R : Replies) (k₀ : Nat) (p₀ : Values) (s₀ : Store Unit) :
    Nat → Values → Store Unit → Prop where
  | initial : Segment R k₀ p₀ s₀ k₀ p₀ s₀
  | values {k : Nat} {p q : Values} {s t : Store Unit}
      (prior : Segment R k₀ p₀ s₀ (k + 1) p s) (reply : R s (.values q) t) :
      Segment R k₀ p₀ s₀ k (p ++ q) t

abbrev History (R : Replies) (n : Nat) := Segment R n [] (store n)

/-- Exact reached-point returned outcomes; host divergence is NOT excluded. -/
def Adequate (host : HostSemantics Unit) (R : Replies) (n : Nat) : Prop :=
  ∀ k p s, History R n (k + 1) p s → ∀ t r,
    host () s [] (.returned t r) ↔ ∃ q, R s q t ∧ r = q.toCore

/-- Separate code/host lookup, not a consequence of function-type frontier preservation. -/
def Lookup (R : Replies) (n : Nat) : Prop :=
  ∀ k p s, History R n (k + 1) p s → s.funcs[0]? = some HostTransport.hostFunction

/-- Only successful NONFINAL replies need to preserve the next host lookup. -/
def LookupAfter (R : Replies) (n : Nat) : Prop :=
  ∀ k p s q t, History R n (k + 1) p s → R s (.values q) t →
    0 < k → t.funcs[0]? = some HostTransport.hostFunction

inductive Outcome (R : Replies) (n : Nat) : Store Unit → NativeResult → Prop where
  | values {p : Values} {t : Store Unit} (history : History R n 0 p t) : Outcome R n t (.values p)
  | trap {k : Nat} {p : Values} {s t : Store Unit}
      (history : History R n (k + 1) p s) (reply : R s .trap t) : Outcome R n t .trap

/-- A number-independent control shape; data carries the remaining call count. -/
inductive Control where
  | body (k : Nat) (p : Values) (s : Store Unit)
  | parked (k : Nat) (p : Values) (s : Store Unit)
  | trapped (w : List Val) (tail : List Admin) (t : Store Unit)
  | frame (t : Store Unit) (r : NativeResult)
  | done (t : Store Unit) (r : NativeResult)

def config : Control → Config Unit
  | .body k p s => body k p s
  | .parked k p s => parked k p s
  | .trapped w tail t => trapped w tail t
  | .frame t r => resultFrame t r
  | .done t r => done t r

def Admitted (R : Replies) (n : Nat) : Control → Prop
  | .body k p s => History R n k p s
  | .parked k p s => History R n (k + 1) p s
  | .trapped _ _ t => Outcome R n t .trap
  | .frame t r => Outcome R n t r
  | .done t r => Outcome R n t r ∧ CallerStart.VoidResult r
/-- No SOS step, including no host-divergence self-step; may include a final result. -/
def Terminal (host : HostSemantics Unit) (c : Config Unit) : Prop := ∀ d, ¬ Step .spec host c d

def HostBlocked (host : HostSemantics Unit) (R : Replies) (n : Nat) (d : Config Unit) : Prop :=
  ∃ k p s, History R n (k + 1) p s ∧ d = parked k p s ∧
    (∀ q t, ¬ R s q t) ∧ ¬ host () s [] .diverged

def ArityBlocked (R : Replies) (n : Nat) (d : Config Unit) : Prop :=
  ∃ p t, History R n 0 p t ∧ p ≠ [] ∧ d = resultFrame t (.values p)

def Finished (R : Replies) (n : Nat) (d : Config Unit) : Prop :=
  ∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ d = done t r

/-- Concrete host-only update: append one fresh mutable numeric global, preserving functions. -/
def bump (s : Store Unit) : Store Unit := {s with globals := s.globals ++ [HostMutation.global.toCore]}

def updatingReplies (reply : Store Unit → NativeResult) : Replies :=
  fun s r t => r = reply s ∧ t = bump s

def updatingHost (reply : Store Unit → NativeResult) : HostSemantics Unit :=
  fun _ s args outcome => args = [] ∧ outcome = .returned (bump s) (reply s).toCore

def emptyReply (_ : Store Unit) : NativeResult := .values []
def wordReply (s : Store Unit) : NativeResult := .values [.int .i32 (BitVec.ofNat 32 (7 + s.globals.length))]
def thirdTrapReply (s : Store Unit) : NativeResult := if s.globals.length = 2 then .trap else wordReply s

end Silmaril.Wasm.V1.SOS.CallSequence
