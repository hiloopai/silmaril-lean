module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily
open Silmaril.Wasm.Execution.Runtime
abbrev Values := CallSchedule.Values
abbrev NativeResult := CallSchedule.NativeResult
/-- Start k must be representable as an actual native unsigned32 index. -/
abbrev Bound (k : Nat) : Prop := k < 2 ^ 32
def index {k : Nat} (hk : Bound k) (i : Fin k) : FuncIdx := ⟨⟨i.val, Nat.lt_trans i.isLt hk⟩⟩
def startIndex {k : Nat} (hk : Bound k) : FuncIdx := ⟨⟨k, hk⟩⟩
def address {k : Nat} (i : Fin k) : FuncAddr := ⟨i.val⟩
def declarations (k : Nat) : List V1.Import :=
  List.ofFn (fun i : Fin k => ⟨"env", toString i.val, .func ⟨0⟩⟩)
def supplied (k : Nat) : List ExternVal := List.ofFn (fun i : Fin k => .func (address i))
def input (k : Nat) : V1.Execution.Store (Fin k) := {funcs := List.ofFn (fun i : Fin k => .host ⟨[], []⟩ i)}
def function {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : V1.Func :=
  ⟨⟨0⟩, [], schedule.map (fun i => .call (index hk i))⟩
def sourceModule {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : V1.Module := {
  types := [⟨[], []⟩], imports := declarations k, funcs := [function hk schedule], start := some (startIndex hk) }
def moduleInstance (k : Nat) : ModuleInst := {
  types := [⟨[], []⟩], funcs := List.ofFn (fun i : Fin k => address i) ++ [⟨k⟩] }
def prepared {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : V1.Execution.Prepared (Fin k) :=
  ⟨{input k with funcs := (input k).funcs ++ [.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule)]}, moduleInstance k, [.invoke ⟨k⟩]⟩
def source {k : Nat} (hk : Bound k) (schedule : List (Fin k)) := (sourceModule hk schedule).toLime.toCore
def store {k : Nat} (hk : Bound k) (schedule : List (Fin k)) := ((prepared hk schedule).store.mapCode V1.Func.toLime).toCore
def coreSupplied (k : Nat) : List Silmaril.Wasm.Execution.Core.ExternAddr := List.ofFn (fun i : Fin k => .func i.val)
def frame (k : Nat) : Silmaril.Wasm.Execution.Core.Frame := ⟨[], (moduleInstance k).toCore⟩
def entry {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : Silmaril.Wasm.Execution.Core.Config (Fin k) :=
  ⟨store hk schedule, frame k, [.plain (.call (startIndex hk))]⟩

/-- One finite-history layer for native and Core stores; no execution assumptions. -/
abbrev Replies (k : Nat) (S : Type) := Fin k → S → NativeResult → S → Prop
inductive Segment {k : Nat} {S : Type} (R : Replies k S)
    (a : List (Fin k)) (p₀ : Values) (s₀ : S) : List (Fin k) → Values → S → Prop where
  | initial : Segment R a p₀ s₀ a p₀ s₀
  | values {i : Fin k} {remaining : List (Fin k)} {p q : Values} {s t : S}
      (prior : Segment R a p₀ s₀ (i :: remaining) p s) (reply : R i s (.values q) t) :
      Segment R a p₀ s₀ remaining (p ++ q) t
inductive Outcome {k : Nat} {S : Type} (R : Replies k S) (schedule : List (Fin k)) (s₀ : S) : S → NativeResult → Prop where
  | values {p : Values} {t : S} (history : Segment R schedule [] s₀ [] p t) : Outcome R schedule s₀ t (.values p)
  | trap {i : Fin k} {remaining : List (Fin k)} {p : Values} {s t : S}
      (history : Segment R schedule [] s₀ (i :: remaining) p s) (reply : R i s .trap t) : Outcome R schedule s₀ t .trap

abbrev NativeStore (k : Nat) := V1.Execution.Store (Fin k)
abbrev NativeHost (k : Nat) := V1.Execution.HostSemantics (Fin k)
def nativeFrame (k : Nat) : Frame := ⟨[], moduleInstance k⟩
def nativeWrap {k : Nat} (s : NativeStore k) (code : List V1.Execution.Admin) : V1.Execution.Config (Fin k) :=
  ⟨s, nativeFrame k, [.frame 0 (nativeFrame k) [.label 0 [] code]]⟩
def nativeCalls {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : List V1.Execution.Admin :=
  schedule.map (fun i => .source (.call (index hk i)))
def nativeBody {k : Nat} (hk : Bound k) (remaining : List (Fin k)) (p : Values) (s : NativeStore k) :=
  nativeWrap s (V1.Execution.values p ++ nativeCalls hk remaining)
def nativeResultFrame {k : Nat} (s : NativeStore k) (r : NativeResult) : V1.Execution.Config (Fin k) :=
  ⟨s, nativeFrame k, [.frame 0 (nativeFrame k) (V1.Execution.result r)]⟩
def nativeDone {k : Nat} (s : NativeStore k) (r : NativeResult) : V1.Execution.Config (Fin k) :=
  ⟨s, nativeFrame k, V1.Execution.result r⟩
def nativeReplies {k : Nat} (host : NativeHost k) : Replies k (NativeStore k) := fun i s r t => host i s [] (.returned t r)
abbrev NativeHistory {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :=
  Segment (nativeReplies host) schedule [] (prepared hk schedule).store
def NativeLookup {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, NativeHistory host hk schedule (i :: remaining) p s → s.funcs[i.val]? = some (.host ⟨[], []⟩ i)
def NativeLookupAfter {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i next remaining p s q t, NativeHistory host hk schedule (i :: next :: remaining) p s →
    host i s [] (.returned t (.values q)) → t.funcs[next.val]? = some (.host ⟨[], []⟩ next)

open Silmaril.Wasm.Execution.Core in
def wrap {k : Nat} (s : Store (Fin k)) (code : List Admin) : Config (Fin k) := ⟨s, frame k, [.frame 0 (frame k) [.label 0 [] code]]⟩
def calls {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : List Silmaril.Wasm.Execution.Core.Admin :=
  schedule.map (fun i => .plain (.call (index hk i)))
def body {k : Nat} (hk : Bound k) (remaining : List (Fin k)) (p : Values) (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) :=
  wrap s (Silmaril.Wasm.Execution.Core.vals (CallSchedule.coreValues p) ++ calls hk remaining)
def resultFrame {k : Nat} (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) (r : NativeResult) : Silmaril.Wasm.Execution.Core.Config (Fin k) :=
  ⟨s, frame k, [.frame 0 (frame k) r.toCore.toAdmin]⟩
def done {k : Nat} (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) (r : NativeResult) : Silmaril.Wasm.Execution.Core.Config (Fin k) :=
  ⟨s, frame k, r.toCore.toAdmin⟩
def hostFunction {k : Nat} (i : Fin k) :=
  Silmaril.Wasm.Execution.Runtime.FuncInst.toCore (.host ⟨[], []⟩ i : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func (Fin k))
abbrev CoreReplies (k : Nat) := Replies k (Silmaril.Wasm.Execution.Core.Store (Fin k))
abbrev History {k : Nat} (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) := Segment R schedule [] (store hk schedule)
def Adequate {k : Nat} (host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)) (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, History R hk schedule (i :: remaining) p s → ∀ t r,
    host i s [] (.returned t r) ↔ ∃ q, R i s q t ∧ r = q.toCore
def Lookup {k : Nat} (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, History R hk schedule (i :: remaining) p s → s.funcs[i.val]? = some (hostFunction i)
def LookupAfter {k : Nat} (R : CoreReplies k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i next remaining p s q t, History R hk schedule (i :: next :: remaining) p s →
    R i s (.values q) t → t.funcs[next.val]? = some (hostFunction next)
def invocation {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : Silmaril.Wasm.Execution.Core.Config (Fin k) :=
  ⟨store hk schedule, frame k, [.ref (.func k), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩

/-- Concrete callback policy; only store updates are computed, not an evaluator. -/
def global {k : Nat} (i : Fin k) : GlobalInst := ⟨.int .i32 (BitVec.ofNat 32 (10 + i.val)), .var⟩
def nativeBump {k : Nat} {Code : Type} (i : Fin k) (s : Silmaril.Wasm.Execution.Runtime.Store Code (Fin k)) :=
  {s with globals := s.globals ++ [global i]}
def runtimeHost {k : Nat} {Code : Type} (reply : Fin k → Nat → NativeResult) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code (Fin k) :=
  fun i s args out => args = [] ∧ out = .returned (nativeBump i s) (reply i s.globals.length)
def bump {k : Nat} (i : Fin k) (s : Silmaril.Wasm.Execution.Core.Store (Fin k)) :=
  {s with globals := s.globals ++ [(global i).toCore]}
def updatingReplies {k : Nat} (reply : Fin k → Nat → NativeResult) : CoreReplies k :=
  fun i s r t => r = reply i s.globals.length ∧ t = bump i s
def updatingHost {k : Nat} (reply : Fin k → Nat → NativeResult) : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k) :=
  fun i s args out => args = [] ∧ out = .returned (bump i s) (reply i s.globals.length).toCore
def emptyReply {k : Nat} (_ : Fin k) (_ : Nat) : NativeResult := .values []
def wordReply {k : Nat} (i : Fin k) (n : Nat) : NativeResult := .values [.int .i32 (BitVec.ofNat 32 (100 * i.val + n))]
def thirdTrapReply {k : Nat} (i : Fin k) (n : Nat) : NativeResult := if i.val == 1 && n == 2 then .trap else wordReply i n
/-- Local destructive control; no adapter or type-frontier contract is claimed. -/
def deletingHost {k : Nat} : NativeHost k := fun _ s args out =>
  args = [] ∧ out = .returned {s with funcs := []} (.values [])
def boolToken (b : Bool) : Fin 2 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
theorem threeBound : Bound 3 := by decide
def mixed : List (Fin 3) := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]
end Silmaril.Wasm.V1.SOS.ImportFamily
