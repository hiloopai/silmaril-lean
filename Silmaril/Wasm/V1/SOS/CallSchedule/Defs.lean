module
public import Silmaril.Wasm.V1.SOS.CallSequence.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallSchedule
open Silmaril.Wasm.Execution.Core
abbrev Values := CallSequence.Values
abbrev NativeResult := CallSequence.NativeResult
abbrev coreValues := CallSequence.coreValues
/-- false names import 0, true names import 1; the actual host tokens differ. -/
def index (b : Bool) : FuncIdx := if b then ⟨1⟩ else ⟨0⟩
def slot (b : Bool) : Nat := (index b).toNat

def function (schedule : List Bool) : V1.Func :=
  ⟨⟨0⟩, [], schedule.map (fun b => .call (index b))⟩
def sourceModule (schedule : List Bool) : V1.Module := {
  types := [⟨[], []⟩], imports := [⟨"env", "left", .func ⟨0⟩⟩, ⟨"env", "right", .func ⟨0⟩⟩],
  funcs := [function schedule], start := some ⟨2⟩ }
def input : V1.Execution.Store Bool := {funcs := [.host ⟨[], []⟩ false, .host ⟨[], []⟩ true]}
def moduleInstance : Silmaril.Wasm.Execution.Runtime.ModuleInst := { types := [⟨[], []⟩], funcs := [⟨0⟩, ⟨1⟩, ⟨2⟩] }
def prepared (schedule : List Bool) : V1.Execution.Prepared Bool :=
  ⟨{ input with funcs := input.funcs ++ [.wasm ⟨[], []⟩ moduleInstance (function schedule)] }, moduleInstance, [.invoke ⟨2⟩]⟩
def store (schedule : List Bool) : Store Bool := ((prepared schedule).store.mapCode V1.Func.toLime).toCore
def source (schedule : List Bool) := (sourceModule schedule).toLime.toCore
def frame : Frame := ⟨[], moduleInstance.toCore⟩
def wrap (s : Store Bool) (code : List Admin) : Config Bool := ⟨s, frame, [.frame 0 frame [.label 0 [] code]]⟩
def hostFunction (b : Bool) : FuncInst Bool :=
  Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.host ⟨[], []⟩ b : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func Bool)
def call (b : Bool) : Admin := .plain (.call (index b))
def invoke (b : Bool) : List Admin := [.ref (.func (slot b)), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]
def calls (schedule : List Bool) : List Admin := schedule.map call
def entry (schedule : List Bool) : Config Bool := ⟨store schedule, frame, [.plain (.call ⟨2⟩)]⟩
def invocation (schedule : List Bool) : Config Bool :=
  ⟨store schedule, frame, [.ref (.func 2), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
def body (remaining : List Bool) (p : Values) (s : Store Bool) : Config Bool := wrap s (vals (coreValues p) ++ calls remaining)
def parked (b : Bool) (remaining : List Bool) (p : Values) (s : Store Bool) : Config Bool :=
  wrap s (vals (coreValues p) ++ (invoke b ++ calls remaining))
def trapped (w : List Val) (tail : List Admin) (s : Store Bool) : Config Bool := wrap s (vals w ++ .trap :: tail)
def resultFrame (s : Store Bool) (r : NativeResult) : Config Bool := ⟨s, frame, [.frame 0 frame r.toCore.toAdmin]⟩
def done (s : Store Bool) (r : NativeResult) : Config Bool := ⟨s, frame, r.toCore.toAdmin⟩
abbrev Replies := Bool → Store Bool → NativeResult → Store Bool → Prop

/-- Schedules, ordered value prefixes and actual post-stores are threaded together. -/
inductive Segment (R : Replies) (remaining₀ : List Bool) (p₀ : Values) (s₀ : Store Bool) :
    List Bool → Values → Store Bool → Prop where
  | initial : Segment R remaining₀ p₀ s₀ remaining₀ p₀ s₀
  | values {b : Bool} {remaining : List Bool} {p q : Values} {s t : Store Bool}
      (prior : Segment R remaining₀ p₀ s₀ (b :: remaining) p s) (reply : R b s (.values q) t) :
      Segment R remaining₀ p₀ s₀ remaining (p ++ q) t
abbrev History (R : Replies) (schedule : List Bool) := Segment R schedule [] (store schedule)
def Adequate (host : HostSemantics Bool) (R : Replies) (schedule : List Bool) : Prop :=
  ∀ b remaining p s, History R schedule (b :: remaining) p s → ∀ t r,
    host b s [] (.returned t r) ↔ ∃ q, R b s q t ∧ r = q.toCore
/-- Only the actual next unresolved import must resolve to its intended host. -/
def Lookup (R : Replies) (schedule : List Bool) : Prop :=
  ∀ b remaining p s, History R schedule (b :: remaining) p s → s.funcs[slot b]? = some (hostFunction b)
def LookupAfter (R : Replies) (schedule : List Bool) : Prop :=
  ∀ b next remaining p s q t, History R schedule (b :: next :: remaining) p s →
    R b s (.values q) t → t.funcs[slot next]? = some (hostFunction next)
inductive Outcome (R : Replies) (schedule : List Bool) : Store Bool → NativeResult → Prop where
  | values {p : Values} {t : Store Bool} (history : History R schedule [] p t) : Outcome R schedule t (.values p)
  | trap {b : Bool} {remaining : List Bool} {p : Values} {s t : Store Bool}
      (history : History R schedule (b :: remaining) p s) (reply : R b s .trap t) : Outcome R schedule t .trap
end Silmaril.Wasm.V1.SOS.CallSchedule
