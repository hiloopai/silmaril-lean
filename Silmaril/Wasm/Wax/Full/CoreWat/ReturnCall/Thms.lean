module

public import Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Example

/-! # Wax `compileWat` output with `become`, read as Core

Two separate read-backs, kept apart:

* **Wax's named text, fallback parse.** `lex_returnCall` (production lexer) and
  `parseCanonical_returnCall` (the canonical parser rejects Wax's named text) give
  `parse_returnCall` through `parseSupported?`'s `Source.module?` fallback, which resolves
  `$t_0`, `$f_0`, `$f_1` and `$n` to indices. Hence `textCore_returnCall`: `returnCallWat` reads
  as exactly `ReturnCallExample.module`.
* **Anonymous canonical re-render.** That module is in `ReturnCallFunctionsExports`, so it
  round-trips through canonical Core WAT (`ReturnCallExample.module_canonicalReadback`, an
  instance of the general `returnCallFunctionsExports_canonicalReadback`).

The source → text stage enters only as the explicit hypothesis `Task.compileWatReturnCall`
(`compileWat_returnCall_core`). This is text read-back, not validation: tail-call type agreement
and operand stacks are not checked. Indirect and reference tail calls are not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_returnCall :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 returnCallWat =
      some returnCallTree := by
  decide +kernel

theorem parseCanonical_returnCall : (parseCanonical? returnCallTree).isNone = true := by
  decide +kernel

theorem parse_returnCall : parseSupported? returnCallTree = some ReturnCallExample.module := by
  rfl

/-- **Wax's named text reads as the exact anonymous module.** -/
theorem textCore_returnCall : CoreWat.textCore returnCallWat = some ReturnCallExample.module := by
  rw [CoreWat.textCore, lex_returnCall, Option.bind_some, parse_returnCall]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the tail-call profile and round-trips through canonical Core WAT. -/
theorem compileWat_returnCall_core (h : Task.compileWatReturnCall) :
    ∃ text, Pipeline.compileWat {} .plain returnCallSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some ReturnCallExample.module ∧
      ReturnCallFunctionsExports ReturnCallExample.module ∧
      canonicalReadback? ReturnCallExample.module = some ReturnCallExample.module :=
  ⟨_, h, textCore_returnCall, ReturnCallExample.module_member,
    ReturnCallExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.ReturnCall
