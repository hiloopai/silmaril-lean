module

public import Silmaril.Wasm.Wax.Full.CoreWat.Block.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.BlockBody.Example

/-! # Wax `compileWat` output with `block` and `if`, read as Core

Two separate read-backs, kept apart:

* **Wax's flat named text, fallback parse.** `lex_block` (production lexer) and
  `parseCanonical_block` (the canonical parser rejects Wax's text) give `parse_block` through
  `parseSupported?`'s `Source.module?` fallback, which folds the flat `block … end` and
  `if … else … end` and resolves `$a` to local index 0. Hence `textCore_block`: `blockWat` reads
  as exactly `BlockBodyExample.module`.
* **Folded canonical re-render.** That module is in `BlockFunctionsExports`, so it round-trips
  through canonical Core WAT (`module_canonicalReadback`). Wax's flat text is not claimed to be
  canonical.

The source → text stage enters only as the explicit hypothesis `Task.compileWatBlock`
(`compileWat_block_core`). Text read-back; labels, scope and stacks are not validated.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Block

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_block :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 blockWat = some blockTree := by
  decide +kernel

theorem parseCanonical_block : (parseCanonical? blockTree).isNone = true := by
  decide +kernel

theorem parse_block : parseSupported? blockTree = some BlockBodyExample.module := by
  rfl

/-- **Wax's flat named text reads as the exact folded anonymous module** (production lexer,
fallback parse). -/
theorem textCore_block : CoreWat.textCore blockWat = some BlockBodyExample.module := by
  rw [CoreWat.textCore, lex_block, Option.bind_some, parse_block]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the structured profile and round-trips through canonical Core WAT. -/
theorem compileWat_block_core (h : Task.compileWatBlock) :
    ∃ text, Pipeline.compileWat {} .plain blockSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some BlockBodyExample.module ∧
      BlockFunctionsExports BlockBodyExample.module ∧
      canonicalReadback? BlockBodyExample.module = some BlockBodyExample.module :=
  ⟨_, h, textCore_block, BlockBodyExample.module_member,
    BlockBodyExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Block
