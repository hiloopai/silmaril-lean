module

public import Silmaril.Wasm.Wax.Full.CoreWat.Local.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Example

/-! # Wax `compileWat` output with parameters, locals and local access, read as Core

Two separate read-backs, kept apart:

* **Wax's named text, fallback parse.** `lex_local` (production lexer) and
  `parseCanonical_local` (the canonical parser rejects Wax's text) give `parse_local` through
  `parseSupported?`'s `Source.module?` fallback, which resolves `$a`, `$b`, `$x` to anonymous
  local indices (parameters first). Hence `textCore_local`: `localWat` reads as exactly
  `LocalBodyExample.module`.
* **Anonymous canonical re-render.** That module is in `LocalFunctionsExports`, so it round-trips
  through canonical Core WAT (`module_canonicalReadback`: `(local i64)`, `local.get 0`,
  `local.set 1`). Wax's named text is not claimed to be canonical.

The source → text stage enters only as the explicit hypothesis `Task.compileWatLocal`
(`compileWat_local_core`). Text read-back, not scope or stack validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Local

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_local :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 localWat = some localTree := by
  decide +kernel

theorem parseCanonical_local : (parseCanonical? localTree).isNone = true := by
  decide +kernel

theorem parse_local : parseSupported? localTree = some LocalBodyExample.module := by
  rfl

/-- **Wax's named text reads as the exact anonymous module** (production lexer, fallback
parse). -/
theorem textCore_local : CoreWat.textCore localWat = some LocalBodyExample.module := by
  rw [CoreWat.textCore, lex_local, Option.bind_some, parse_local]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the local profile and round-trips through canonical Core WAT. -/
theorem compileWat_local_core (h : Task.compileWatLocal) :
    ∃ text, Pipeline.compileWat {} .plain localSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some LocalBodyExample.module ∧
      LocalFunctionsExports LocalBodyExample.module ∧
      canonicalReadback? LocalBodyExample.module = some LocalBodyExample.module :=
  ⟨_, h, textCore_local, LocalBodyExample.module_member,
    LocalBodyExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Local
