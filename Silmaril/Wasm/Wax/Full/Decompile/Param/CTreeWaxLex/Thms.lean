module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxLex

/-! # The production WAT lexer on Wax's rendering of every lowered constant tree

* **The lexer endpoint** (`sexpWatFullExec_ctreeWaxText`):
  `sexpWatFullExec? .core3 (ctreeWaxText t c) = some (ctreeWaxTree t c)`, for every integer type
  and every constant tree. This is the actual read-back lexer, which tries the original lexer
  first (`sexpWatExec_ctreeWaxText`).
* **Rendering, then lexing** (`renderModule_ctreeLowered_lexes`): the text
  `Wat.renderModule .plain (ctreeLowered t c)` produces lexes to `ctreeWaxTree t c`.

The function field's body in `ctreeWaxTree t c` is exactly `c.srcToks`, the tokens the plain
expression cursor reads (`CTreeSourceParse`). In particular, every constant's signed decimal
spelling lexes to one plain `sym` atom. Unconditional; `ctreeLowered t c` is the lowering
**model**, and no lowering theorem is claimed. Identifier-form, not canonical Core WAT. No parse
of the tree beyond its body tokens is claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding.Wat

/-- The original executable lexer reads `ctreeWaxText t c` as `ctreeWaxTree t c`. -/
theorem sexpWatExec_ctreeWaxText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    sexpWatExec? .core3 (ctreeWaxText t c) = some (ctreeWaxTree t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.sexpWatExec_ctreeWaxText t c

/-- **The production read-back lexer reads Wax's rendering as the identifier-form tree.** -/
theorem sexpWatFullExec_ctreeWaxText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    sexpWatFullExec? .core3 (ctreeWaxText t c) = some (ctreeWaxTree t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.sexpWatFullExec_ctreeWaxText t c

/-- Wax's rendering of every lowered constant tree lexes to `ctreeWaxTree t c`. -/
theorem renderModule_ctreeLowered_lexes (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ txt, Wat.renderModule .plain (ctreeLowered t c) = .ok txt ∧
      sexpWatFullExec? .core3 txt = some (ctreeWaxTree t c) :=
  ⟨_, renderModule_ctreeLowered_eq t c, sexpWatFullExec_ctreeWaxText t c⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
