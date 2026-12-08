module

public import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Defs
import Silmaril.Languages.Starlark.Modules.Continuation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module.Continuation

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend

theorem runUtf8_sound (source : ByteArray) (out : Modules.Result Modules.Published)
    (ran : Module.Continuation.runUtf8 source = .ok (.done out)) : Module.runUtf8 source = .ok out := by
  unfold Module.Continuation.runUtf8 at ran
  unfold Module.runUtf8 Module.runUtf8With
  cases parsed : Module.parseUtf8With .legacy source with
  | error fault => simp [parsed, Except.mapError, bind, Except.bind] at ran
  | ok ast =>
    simp [parsed, Except.mapError, bind, Except.bind] at ran
    simp [Except.mapError, bind, Except.bind, Module.ParsedModule.run, Modules.Resolve.runModule]
    cases linked : Modules.Resolve.resolve ast.toCommands with
    | error fault => simp [linked] at ran
    | ok resolved =>
      have done : Modules.Continuation.initializeModule resolved.program resolved.source {} = .done out := by
        simpa [linked, pure, Except.pure] using ran
      have same := Modules.Continuation.initializeModule_sound _ _ (fun _ => none) _ _ done
      simp [same]

end Silmaril.Proofs.Languages.Starlark.Frontend.Module.Continuation
