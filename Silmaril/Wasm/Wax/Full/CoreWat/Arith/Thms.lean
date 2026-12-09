module

public import Silmaril.Wasm.Wax.Full.CoreWat.Arith.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Example

/-! # Wax `compileWat` output with straight-line arithmetic, read as Core

Two separate read-backs, kept apart:

* **Wax's text, fallback parse.** `lex_arith` (production lexer) and `parseCanonical_arith` (the
  canonical parser rejects Wax's text) give `parse_arith` through `parseSupported?`'s
  `Source.module?` fallback, hence `textCore_arith`: `arithWat` reads as exactly
  `StraightBodyExample.module`, every body instruction and constant bit pattern included.
* **Canonical re-render.** That module is in `StraightFunctionsExports`, so it round-trips through
  canonical Core WAT (`module_canonicalReadback`, whose text spells `1.5` and `-0.0` as
  `0x1.8p+0` and `-0x0p+0`). Wax's text is not claimed to be canonical.

The source → text stage enters only as the explicit hypothesis `Task.compileWatArith`
(`compileWat_arith_core`). Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Arith

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_arith :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 arithWat = some arithTree := by
  decide +kernel

theorem parseCanonical_arith : (parseCanonical? arithTree).isNone = true := by
  decide +kernel

theorem parse_arith : parseSupported? arithTree = some StraightBodyExample.module := by
  rfl

/-- **Wax's text reads as the exact module** (production lexer, fallback parse). -/
theorem textCore_arith : CoreWat.textCore arithWat = some StraightBodyExample.module := by
  rw [CoreWat.textCore, lex_arith, Option.bind_some, parse_arith]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the straight-line profile and round-trips through canonical Core WAT. -/
theorem compileWat_arith_core (h : Task.compileWatArith) :
    ∃ text, Pipeline.compileWat {} .plain arithSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some StraightBodyExample.module ∧
      StraightFunctionsExports StraightBodyExample.module ∧
      canonicalReadback? StraightBodyExample.module = some StraightBodyExample.module :=
  ⟨_, h, textCore_arith, StraightBodyExample.module_member,
    StraightBodyExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Arith
