module

public import Silmaril.Wasm.Wax.Full.CoreWat.Call.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Example

/-! # Wax `compileWat` output with `return`, calls and global access, read as Core

Two separate read-backs, kept apart:

* **Wax's named text, fallback parse.** `lex_call` (production lexer) and `parseCanonical_call`
  (the canonical parser rejects Wax's text) give `parse_call` through `parseSupported?`'s
  `Source.module?` fallback, which resolves `$g_0`, `$f_0` and `$a` to index 0. Hence
  `textCore_call`: `callWat` reads as exactly `CallGlobalExample.module`.
* **Anonymous canonical re-render.** That module is in `CallFunctionsExports`, so it round-trips
  through canonical Core WAT (`module_canonicalReadback`) with no scope premise.

Index scope of the module (`bump_inScope`, `twice_inScope`) is separate evidence. The source → text
stage enters only as the explicit hypothesis `Task.compileWatCall` (`compileWat_call_core`).
Text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Call

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_call :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 callWat = some callTree := by
  decide +kernel

theorem parseCanonical_call : (parseCanonical? callTree).isNone = true := by
  decide +kernel

theorem parse_call : parseSupported? callTree = some CallGlobalExample.module := by
  rfl

/-- **Wax's named text reads as the exact anonymous module.** -/
theorem textCore_call : CoreWat.textCore callWat = some CallGlobalExample.module := by
  rw [CoreWat.textCore, lex_call, Option.bind_some, parse_call]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the call profile and round-trips through canonical Core WAT. -/
theorem compileWat_call_core (h : Task.compileWatCall) :
    ∃ text, Pipeline.compileWat {} .plain callSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some CallGlobalExample.module ∧
      CallFunctionsExports CallGlobalExample.module ∧
      canonicalReadback? CallGlobalExample.module = some CallGlobalExample.module :=
  ⟨_, h, textCore_call, CallGlobalExample.module_member,
    CallGlobalExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Call
