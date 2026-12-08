module

public import Silmaril.Languages.Starlark.Modules.Continuation.Defs
import Silmaril.Languages.Starlark.Functions.Continuation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Modules.Continuation

open Silmaril.Languages.Starlark
open Functions Functions.Continuation Modules

theorem runCommands_sound (program : Program) (host : Catalog) (commands : List Command)
    (state : Lists.State) (out : Modules.Result Unit)
    (ran : Modules.Continuation.runCommands program commands state = .done out) :
    Modules.runCommands program host commands state = out := by
  induction commands generalizing state with
  | nil => exact Progress.done.inj ran
  | cons command rest ih =>
    cases command with
    | load => contradiction
    | exec checked =>
      simp only [Modules.Continuation.runCommands] at ran
      rw [Modules.runCommands.eq_def]
      dsimp only
      rw [Modules.runCommand.eq_def]
      dsimp only
      cases body : Functions.Continuation.runBody program checked.body state with
      | unsupported => simp [body] at ran
      | entryFault => simp [body] at ran
      | done next =>
        rw [Functions.Continuation.runBody_sound _ _ _ _ body]
        cases next with
        | error error reached => simpa only [body, afterCode, Progress.done.injEq] using ran
        | ok flow reached =>
          apply ih reached
          simpa only [body] using ran

theorem initializeModule_sound (program : Program) (source : Source) (host : Catalog)
    (caller : Lists.State) (out : Modules.Result Published)
    (ran : Modules.Continuation.initializeModule program source caller = .done out) :
    Modules.initializeModule program host source caller = out := by
  unfold Modules.Continuation.initializeModule at ran
  unfold Modules.initializeModule
  cases checked : validateSource program source with
  | error =>
    simp only [checked] at ran
    exact Progress.done.inj ran
  | ok u =>
    cases u
    simp only [checked] at ran
    cases commands : Modules.Continuation.runCommands program source.commands (enter source caller) with
    | unsupported => simp [commands] at ran
    | entryFault => simp [commands] at ran
    | done reached =>
      rw [runCommands_sound program host _ _ _ commands]
      exact Progress.done.inj (by simpa only [commands] using ran)

end Silmaril.Proofs.Languages.Starlark.Modules.Continuation
