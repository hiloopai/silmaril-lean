module

public import Silmaril.Languages.Python.Symbolic.CheckedRange.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs

/-! An unchanged Python generator driver, through the checked source/entry API.
Invocation and next are module-level source statements, not caller assumptions. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange.Driver
open Core.Closure

/-- AST emitted for a definition followed by `it = gen()` and `x = next(it)`. -/
def source (stop : Nat) : Source.Module :=
  { body := (CheckedRange.source stop).body ++
    [.assignTargets [.name "it"] (.callWith (.name "gen") []),
     .assignTargets [.name "x"] (.callWith (.name "next") [(.positional, .name "it")])] }

/-- Only the explicitly needed stock builtins, supplied through builtin fallback. -/
def stockSpace : Core.Module.SeededCall.Namespace :=
  ⟨[], [("range", .builtin .range), ("next", .builtin (.iterator .next))]⟩

/-- Observe actual compilation and execution; compilation failure is not replaced
by a hand-built program. -/
def observe (stop : Nat) : Option Compile.ModuleEntry.Functions.Run.Seeded.Observation :=
  match Compile.ModuleEntry.Functions.Run.compile (source stop) with
  | .error _ => none
  | .ok compiled => some (Compile.ModuleEntry.Functions.Run.Seeded.run stockSpace compiled)

/-- Exact reached source prefix after definition publication and nullary call;
no range cells exist yet and the returned iterator is the saved checked frame. -/
def created (stop : Nat) : Compile.ModuleEntry.Functions.Run.Seeded.Observation :=
  { residual := (stockSpace.bindGlobal "gen" (.generatorFunction (expected stop))).bindGlobal
      "it" (.liveIterator ⟨0⟩)
    completion := .ok ()
    calls := [⟨"gen", ⟨.ok (.liveIterator ⟨0⟩), none⟩⟩]
    heap := entryHeap stop
    lists := .empty }

/-- The existing seeded runner's actual global lookup at the source prefix,
including its module bindings and explicit builtin fallback. -/
def reachedGlobals (stop : Nat) (table : Core.Closure.Executor.CodeTable) : Core.Closure.Executor.GlobalLookup :=
  Compile.ModuleEntry.Functions.Run.Seeded.generatorGlobals (created stop).residual
    { table, heap := (created stop).heap, fuel := 1000 }

/-- Exact successful driver observation, including both reached native calls. -/
def yielded : Compile.ModuleEntry.Functions.Run.Seeded.Observation :=
  { residual := ((stockSpace.bindGlobal "gen" (.generatorFunction (expected 1))).bindGlobal
      "it" (.liveIterator ⟨0⟩)).bindGlobal "x" (.int 0)
    completion := .ok ()
    calls := [⟨"gen", ⟨.ok (.liveIterator ⟨0⟩), none⟩⟩, ⟨"next", ⟨.ok (.int 0), none⟩⟩]
    heap := yieldedHeap 1
    lists := .empty }

/-- Exhaustion is delivered by next, after handle/range allocation, with no x binding. -/
def exhausted : Compile.ModuleEntry.Functions.Run.Seeded.Observation :=
  { residual := (stockSpace.bindGlobal "gen" (.generatorFunction (expected 0))).bindGlobal
      "it" (.liveIterator ⟨0⟩)
    completion := .error (.raised (.runtime (.raisedInstance (.empty .stopIteration))))
    calls := [⟨"gen", ⟨.ok (.liveIterator ⟨0⟩), none⟩⟩,
      ⟨"next", ⟨.error (.raised (.runtime (.raisedInstance (.empty .stopIteration)))), none⟩⟩]
    heap := closedHeap (rangeHeap 0)
    lists := .empty }

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver
