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

end Silmaril.Languages.Python.Symbolic.CheckedRange.Driver
