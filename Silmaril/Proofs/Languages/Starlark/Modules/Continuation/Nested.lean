module

public import Silmaril.Languages.Starlark.Modules.Continuation.Nested.Defs
import Silmaril.Languages.Starlark.Functions.Continuation.Nested.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Modules.Continuation.Nested

open Silmaril.Languages.Starlark
open Functions Functions.Continuation.Nested Modules

theorem runCommands_sound (program : Program) (budget : Nat) (host : Catalog) (commands : List Command)
    (state : Lists.State) (out : Modules.Result Unit)
    (ran : Modules.Continuation.Nested.runCommands program budget commands state = .done out) :
    Modules.runCommands program host commands state = out := by
  induction commands generalizing state with
  | nil => exact Functions.Continuation.Nested.Result.done.inj ran
  | cons command rest ih =>
    cases command with
    | load => contradiction
    | exec checked =>
      simp only [Modules.Continuation.Nested.runCommands] at ran
      rw [Modules.runCommands.eq_def]
      dsimp only
      rw [Modules.runCommand.eq_def]
      dsimp only
      cases body : Functions.Continuation.Nested.runBody program budget checked.body state with
      | stopped => simp [body] at ran
      | done next =>
        rw [Functions.Continuation.Nested.runBody_sound _ _ _ _ _ body]
        cases next with
        | error error reached => simpa only [body, afterCode, Functions.Continuation.Nested.Result.done.injEq] using ran
        | ok flow reached =>
          apply ih reached
          simpa only [body] using ran

theorem initializeModule_sound (program : Program) (budget : Nat) (source : Source) (host : Catalog)
    (caller : Lists.State) (out : Modules.Result Published)
    (ran : Modules.Continuation.Nested.initializeModule program budget source caller = .done out) :
    Modules.initializeModule program host source caller = out := by
  unfold Modules.Continuation.Nested.initializeModule at ran
  unfold Modules.initializeModule
  cases checked : validateSource program source with
  | error =>
    simp only [checked] at ran
    exact Functions.Continuation.Nested.Result.done.inj ran
  | ok u =>
    cases u
    simp only [checked] at ran
    cases commands : Modules.Continuation.Nested.runCommands program budget source.commands (enter source caller) with
    | stopped => simp [commands] at ran
    | done reached =>
      rw [runCommands_sound program budget host _ _ _ commands]
      exact Functions.Continuation.Nested.Result.done.inj (by simpa only [commands] using ran)

end Silmaril.Proofs.Languages.Starlark.Modules.Continuation.Nested
