module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
public import Silmaril.Wasm.Execution.ForthFunctions.Examples
public import Silmaril.Wasm.Det.GrowTrap.Litmus.Defs

/-! # Recovery and retry on actual Core modules -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Examples

open Core Numerics SingleThreaded SingleThreaded.Det

def pair : Request := ⟨"pair", [.i32 10, .i64 20]⟩

/-- Start sets the global to three. The failing call writes eight before
trapping. The next valid call still sees eight, even across a throw. -/
def queries : List Request :=
  [pair, ⟨"fail", [.i32 8]⟩, ⟨"absent", []⟩, ⟨"set", [.i64 9]⟩,
    ⟨"set", [.i32 9, .i32 10]⟩, ⟨"raise", []⟩, pair, ⟨"set", [.i32 6]⟩, pair]

def replies : List Reply :=
  [.done (.values [.i64 20, .i32 13]), .done .trap, .rejected, .rejected,
    .rejected, .done (.throw 0), .done (.values [.i64 20, .i32 18]),
    .done (.values []), .done (.values [.i64 20, .i32 16])]

theorem recovered : trace? neverFail 100 100 (ForthFunctions.Examples.input false) queries =
    some replies := by decide +kernel

theorem recovery_core :
    ∃ ready t, Loaded (profile neverFail) noHost (ForthFunctions.Examples.input false) ready ∧
      Run (Call (profile neverFail) noHost ready.instance_) ready.store queries t replies :=
  trace?_sound (by constructor <;> simp [ForthFunctions.Examples.input]) recovered

theorem short_budget :
    trace? neverFail 100 0 (ForthFunctions.Examples.input false) queries = none := by decide +kernel

open Silmaril.Wasm.Det.GrowTrap.Litmus

/-- An actual one-page growth request, within the declared maximum. -/
def grow : Request := ⟨"unguarded", []⟩
def instance_ : ModuleInst := growPrep.1.frame.module
def refuse : GrowOracle := fun _ _ _ _ => true
def denied : Reply := .done (.values [.i32 (-1)])
def accepted : Reply := .done (.values [.i32 0])

theorem loaded : Loaded (profile neverFail) noHost ⟨{}, growMod, []⟩ ⟨growStore, instance_⟩ :=
  Loaded.of_start (n := 64) (by constructor <;> simp) (by rfl')

theorem failed : call? refuse 64 instance_ growStore grow = some (growStore, denied) := by rfl'

theorem succeeded : (call? neverFail 64 instance_ growStore grow).map Prod.snd = some accepted :=
  by decide +kernel

theorem failure_core : Call (profile refuse) noHost instance_ growStore grow growStore denied :=
  (call_iff loaded.after).mpr ⟨64, failed⟩

theorem success_core : ∃ t, Call (profile neverFail) noHost instance_ growStore grow t accepted := by
  obtain ⟨⟨t, r⟩, h, eq⟩ := Option.map_eq_some_iff.mp succeeded
  cases eq
  exact ⟨t, (call_iff loaded.after).mpr ⟨64, h⟩⟩

/-- One specification profile permits a refusal and then a successful retry
of the same request at the unchanged store. -/
theorem permitted_retry (nd : Bool) :
    ∃ t, Run (Call (Profile.spec nd {}) noHost instance_) growStore [grow, grow] t
      [denied, accepted] := by
  obtain ⟨t, h⟩ := success_core
  exact ⟨t, .cons (failure_core.permitted nd) (.cons (h.permitted nd) (.nil t))⟩

/-- No fixed oracle realizes both calls from this store. -/
theorem no_fixed_oracle (o : GrowOracle) (t : Store Nat)
    (h : Call (profile o) noHost instance_ growStore grow growStore denied) :
    ¬ Call (profile o) noHost instance_ growStore grow t accepted :=
  fun h' => (by decide +kernel : denied ≠ accepted) (h.unique h').2

end Silmaril.Wasm.Execution.ForthEngine.Session.Examples
