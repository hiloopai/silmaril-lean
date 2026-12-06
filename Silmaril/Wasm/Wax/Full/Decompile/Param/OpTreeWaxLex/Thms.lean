module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex

/-! # The production WAT lexer reads Wax's rendering of a lowered operator tree

**Unconditional:**
* `sexpWatFullExec_waxText`: the production read-back lexer `sexpWatFullExec? .core3` reads Wax's
  own rendering `waxText t e` as exactly the identifier-form document `waxTree t e`, for every
  integer type `t` and operator tree `e`. (`sexpWatExec_waxText` is the same for the original
  lexer, which `sexpWatFullExec?` tries first.)
* `renderModule_treeLowered_lexes`: composed with the exact rendering, the text that
  `Wat.renderModule .plain` produces for `treeLowered t e` lexes to `waxTree t e`.

The proof reads the text as *pieces*: whitespace, parentheses, `Tidchar` words and one plain
string, `"run"`. The production `lexGo` reads well-formed pieces as their tokens, with each piece
followed by a space, a newline or `)`. The header lines are fixed per type and are
kernel-checked; there is one line per body instruction. The tokens then bracket to `waxTree`.

**Under exactly `Task.lowerTree t e`:** `compileWat_lexes_of_lowerTree`. Production `compileWat`
on the decompiler's rendered source returns `waxText t e`, which lexes to `waxTree t e`.

`waxTree` is identifier-form WAT (`$t_0`, `$f_0`, `$x_k`, an inline export, named type use and
parameters). It is not canonical Core WAT, and nothing here equates it with the canonical
toolkit's rendering. **No parse of `waxTree` is claimed.** Reading it to a module through
`parseSupported?` is a separate step.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding.Wat

/-- The original executable lexer reads `waxText t e` as `waxTree t e`. -/
theorem sexpWatExec_waxText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    sexpWatExec? .core3 (waxText t e) = some (waxTree t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.sexpWatExec_waxText t e

/-- **The production read-back lexer reads Wax's rendering as the identifier-form tree.** -/
theorem sexpWatFullExec_waxText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    sexpWatFullExec? .core3 (waxText t e) = some (waxTree t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.sexpWatFullExec_waxText t e

/-- Wax's rendering of every lowered operator tree lexes to `waxTree t e`. -/
theorem renderModule_treeLowered_lexes (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ txt, Wat.renderModule .plain (treeLowered t e) = .ok txt ∧
      sexpWatFullExec? .core3 txt = some (waxTree t e) :=
  ⟨_, renderModule_treeLowered_eq t e, sexpWatFullExec_waxText t e⟩

/-- **`compileWat`'s text lexes to `waxTree t e`**, under exactly `Task.lowerTree t e`. -/
theorem compileWat_lexes_of_lowerTree (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hL : Task.lowerTree t e) :
    ∃ s, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) ∧
      sexpWatFullExec? .core3 (waxText t e) = some (waxTree t e) := by
  obtain ⟨s, hr, hc⟩ := compileWat_eq_waxText_of_lowerTree t e hL
  exact ⟨s, hr, hc, sexpWatFullExec_waxText t e⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
