module

public import Silmaril.Wasm.Wax.Full.CoreWat.Loop.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LoopBranch.Example

/-! # Wax `compileWat` output with a labelled `loop` and branches, read as Core

Two separate read-backs, kept apart:

* **Wax's flat named text, fallback parse.** `lex_loop` (production lexer) and
  `parseCanonical_loop` (the canonical parser rejects Wax's text) give `parse_loop` through
  `parseSupported?`'s `Source.module?` fallback, which folds the flat structure and resolves the
  named labels to relative depths: each `br $l` becomes `br 1`, under the `if`. Hence
  `textCore_loop`: `loopWat` reads as exactly `LoopBranchExample.module`.
* **Folded canonical re-render.** That module is in `LoopFunctionsExports`, so it round-trips
  through canonical Core WAT (`module_canonicalReadback`), with no branch-scope premise.

Branch scope of the module (`count_inScope`, `brk_inScope`) is separate evidence. The source → text
stage enters only as the explicit hypothesis `Task.compileWatLoop` (`compileWat_loop_core`).
Text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.CoreWat.Loop

open Silmaril Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem lex_loop :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 loopWat = some loopTree := by
  decide +kernel

theorem parseCanonical_loop : (parseCanonical? loopTree).isNone = true := by
  decide +kernel

theorem parse_loop : parseSupported? loopTree = some LoopBranchExample.module := by
  rfl

/-- **Wax's flat named text reads as the exact folded module with relative depths.** -/
theorem textCore_loop : CoreWat.textCore loopWat = some LoopBranchExample.module := by
  rw [CoreWat.textCore, lex_loop, Option.bind_some, parse_loop]

/-- **Source → exact Core module**, under the explicit staged hypothesis: `compileWat`'s text reads
as the module, which is in the loop profile and round-trips through canonical Core WAT. -/
theorem compileWat_loop_core (h : Task.compileWatLoop) :
    ∃ text, Pipeline.compileWat {} .plain loopSrc.toUTF8 = .ok text ∧
      CoreWat.textCore text = some LoopBranchExample.module ∧
      LoopFunctionsExports LoopBranchExample.module ∧
      canonicalReadback? LoopBranchExample.module = some LoopBranchExample.module :=
  ⟨_, h, textCore_loop, LoopBranchExample.module_member,
    LoopBranchExample.module_canonicalReadback⟩

end Silmaril.Wasm.Wax.Full.CoreWat.Loop
