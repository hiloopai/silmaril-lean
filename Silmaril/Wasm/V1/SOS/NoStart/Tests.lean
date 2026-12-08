module

public import Silmaril.Wasm.V1.SOS.NoStart.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NoStart
open Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open Silmaril.Wasm.V1.Execution
open Silmaril.Wasm.V1.Validation

/-- Real allocation, not an empty-module identity example. -/
def globalModule : Module := { globals := [⟨⟨.const, .i32⟩, [.intConst .i32 42]⟩] }

theorem global_valid : ModuleValid globalModule where
  types := by simp [globalModule]
  imports := by simp [globalModule]
  functions := by simp [globalModule]
  tables := by simp [globalModule]
  memories := by simp [globalModule]
  globals := by
    intro g hg
    simp only [globalModule, List.mem_singleton] at hg
    subst g
    exact ⟨.singleton (.intConst .i32 42), by
      intro i hi
      simp only [Global.init, List.mem_singleton] at hi
      subst i; exact .intConst .i32 42⟩
  elements := by simp [globalModule]
  data := by simp [globalModule]
  start := by simp [globalModule, StartValid]
  exports := by simp [globalModule]
  uniqueExports := by simp [globalModule]
  singleTable := by decide
  singleMemory := by decide

def globalPrepared {H : Type} (s : Store H) : Prepared H := {
  store := {s with globals := s.globals ++ [⟨.int .i32 42, .const⟩]}
  module := {globals := [⟨s.globals.length⟩]}
  start := [] }

theorem global_ready {H : Type} (s : Store H) :
    prepare s globalModule = .ready (globalPrepared s) := by
  simp [prepare, globalModule, prepare?, allocate?, constExpr?, constInstr?,
    importedInstance, addresses, globalPrepared]

-- Native Instantiation of the actual allocated state and its exact frontier.
example {H : Type} (host : HostSemantics H) (s : Store H) :
    Instantiation host s globalModule [] (globalPrepared s).store
      (globalPrepared s).module (.values []) :=
  (instantiation_iff host global_valid (global_ready s)).mpr ⟨rfl, rfl, rfl⟩
example {H : Type} (s : Store H) :
    ((globalPrepared s).module.globals, (globalPrepared s).store.globals.length) =
      ([⟨s.globals.length⟩], s.globals.length + 1) := by simp [globalPrepared]
example {H : Type} (s : Store H) :
    run 0 (globalPrepared s) = (initial (globalPrepared s), .fuelLimit) := rfl
example {H : Type} (s : Store H) :
    run 1 (globalPrepared s) =
      (⟨(globalPrepared s).store, ⟨[], (globalPrepared s).module⟩, []⟩, .returned) := rfl

/-- Valid static module, but its byte cannot fit in the zero-page memory. -/
def boundsFailure : Module := {
  memories := [⟨⟨0, none⟩⟩]
  data := [⟨⟨0⟩, [.intConst .i32 0], ⟨#[1]⟩⟩] }

theorem bounds_valid : ModuleValid boundsFailure where
  types := by simp [boundsFailure]
  imports := by simp [boundsFailure]
  functions := by simp [boundsFailure]
  tables := by simp [boundsFailure]
  memories := by simp [boundsFailure, MemoryTypeValid, LimitsValid]
  globals := by simp [boundsFailure]
  elements := by simp [boundsFailure]
  data := by
    intro d hd
    simp only [boundsFailure, List.mem_singleton] at hd
    subst d
    refine ⟨⟨_, rfl⟩, .singleton (.intConst .i32 0), ?_⟩
    intro i hi
    simp only [Data.offset, List.mem_singleton] at hi
    subst i; exact .intConst .i32 0
  start := by simp [boundsFailure, StartValid]
  exports := by simp [boundsFailure]
  uniqueExports := by simp [boundsFailure]
  singleTable := by decide
  singleMemory := by decide

example : prepare ({} : Store Unit) boundsFailure = .preparationFailure := rfl
example (host : HostSemantics Unit) (after : Store Unit) (module : ModuleInst)
    (outcome : Result) : ¬ Instantiation host {} boundsFailure [] after module outcome :=
  failure_no_instantiation host rfl
example : prepare ({} : Store Unit) { start := some ⟨0⟩ } = .admissionFailure := rfl
example : prepare ({} : Store Unit)
    { imports := [⟨"env", "x", .global ⟨.const, .i32⟩⟩] } = .admissionFailure := rfl
example {H : Type} (host : HostSemantics H) (s : Store H) :
    ¬ Instantiation host s globalModule [] (globalPrepared s).store
      (globalPrepared s).module .trap := by
  intro h
  have := ((instantiation_iff host global_valid (global_ready s)).mp h).2.2
  cases this

#print axioms ready_iff
#print axioms failure_iff
#print axioms failure_no_instantiation
#print axioms instantiation_iff
#print axioms initial_eq
#print axioms run_sound
#print axioms entry_return
#print axioms global_valid
#print axioms global_ready
#print axioms bounds_valid
end Silmaril.Wasm.V1.SOS.NoStart
