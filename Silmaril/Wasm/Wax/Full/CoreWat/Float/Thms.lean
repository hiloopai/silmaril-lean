module

public import Silmaril.Wasm.Wax.Full.CoreWat.Float.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Example

/-! # Wax `compileWat` output with float constants, read as Core

Two separate read-backs, kept apart:

* **Wax's text, fallback parse.** `lex_float` (production lexer) and `parseCanonical_float` (the
  canonical parser rejects Wax's text) give `parse_float` through `parseSupported?`'s
  `Source.module?` fallback, hence `textCore_float`: `floatWat` reads as exactly
  `FloatFunctionExample.module` (types `() → f32`, `() → f64`; bodies with bits `0xFF800001` and
  `0x8000000000000000`; exports `"nan"`, `"negzero"`).
* **Canonical re-render.** That module is in `FloatConstFunctionsExports`, so it round-trips
  through canonical Core WAT (`module_canonicalReadback`, whose text spells the second constant
  `-0x0p+0`). Wax's text is not claimed to be canonical.

The source → text stage enters only as the explicit hypothesis `Task.compileWatFloat`
(`compileWat_float_core`). Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Float

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_float :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 floatWat = some floatTree := by
  decide +kernel

theorem parseCanonical_float : (parseCanonical? floatTree).isNone = true := by
  decide +kernel

theorem parse_float : parseSupported? floatTree = some FloatFunctionExample.module := by
  rfl

/-- **Wax's text reads as the exact module** (production lexer, fallback parse). -/
theorem textCore_float : CoreWat.textCore floatWat = some FloatFunctionExample.module := by
  rw [CoreWat.textCore, lex_float, Option.bind_some, parse_float]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which also round-trips through canonical Core WAT. -/
theorem compileWat_float_core (h : Task.compileWatFloat) :
    ∃ text, Pipeline.compileWat {} .plain floatSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some FloatFunctionExample.module ∧
      canonicalReadback? FloatFunctionExample.module = some FloatFunctionExample.module :=
  ⟨_, h, textCore_float, FloatFunctionExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Float
