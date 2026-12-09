module

public import Silmaril.Wasm.Wax.Full.CoreWat.Global.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Example

/-! # Wax `compileWat` output with numeric globals, read as Core

Two separate read-backs, kept apart:

* **Wax's text, fallback parse.** `lex_global` (production lexer) and `parseCanonical_global` (the
  canonical parser rejects Wax's text) give `parse_global` through `parseSupported?`'s
  `Source.module?` fallback, hence `textCore_global`: `globalWat` reads as exactly
  `NumGlobalExportExample.module`, every global's mutability and initializer bits included.
* **Canonical re-render.** That module is in `NumConstFunctionsExports`, so it round-trips through
  canonical Core WAT (`module_canonicalReadback`, whose text spells `-0.0` and `1.0` as `-0x0p+0`
  and `0x1p+0`). Wax's text is not claimed to be canonical.

The source → text stage enters only as the explicit hypothesis `Task.compileWatGlobal`
(`compileWat_global_core`). Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Global

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_global :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 globalWat = some globalTree := by
  decide +kernel

theorem parseCanonical_global : (parseCanonical? globalTree).isNone = true := by
  decide +kernel

theorem parse_global : parseSupported? globalTree = some NumGlobalExportExample.module := by
  rfl

/-- **Wax's text reads as the exact module** (production lexer, fallback parse). -/
theorem textCore_global : CoreWat.textCore globalWat = some NumGlobalExportExample.module := by
  rw [CoreWat.textCore, lex_global, Option.bind_some, parse_global]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the numeric-global profile and round-trips through canonical Core WAT. -/
theorem compileWat_global_core (h : Task.compileWatGlobal) :
    ∃ text, Pipeline.compileWat {} .plain globalSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some NumGlobalExportExample.module ∧
      NumConstFunctionsExports NumGlobalExportExample.module ∧
      canonicalReadback? NumGlobalExportExample.module = some NumGlobalExportExample.module :=
  ⟨_, h, textCore_global, NumGlobalExportExample.module_member,
    NumGlobalExportExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Global
