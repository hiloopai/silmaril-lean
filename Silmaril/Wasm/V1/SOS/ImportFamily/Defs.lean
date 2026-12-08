module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily
open Silmaril.Wasm.Execution.Runtime
abbrev Values := CallSchedule.Values
abbrev NativeResult := CallSchedule.NativeResult
/-- Start k must be representable as an actual native unsigned32 index. -/
def Bound (k : Nat) : Prop := k < 2 ^ 32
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
end Silmaril.Wasm.V1.SOS.ImportFamily
