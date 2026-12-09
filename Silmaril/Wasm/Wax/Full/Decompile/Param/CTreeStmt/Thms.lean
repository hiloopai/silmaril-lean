module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeStmt

/-! # Constant trees with integer literal leaves as function-body statements

**`stmtRT_ct t c : StmtRT (ctStmt t c)`.** Every constant tree is a #9770 body statement. These
trees have integer literal leaves of every `i32`/`i64` bit pattern, the two parameters, every
integer binary operator, rotations, and literal rotation receivers. The proof reuses, read-only:
* **render:** `CTreeText.render_ctree` at `pStmt`, with no extra parentheses because a constant
  tree never starts with a block (`CTreeModuleRender.startsWithBlock_cwax`);
* **lexer:** `LexInt.seg_ctree` before `;`. The text's first scalar is never a space or tab
  (`LexInt.CTree.text_head`), and the text is ASCII (`LexInt.CTreeModule.text_ascii`). The
  statement-level kinds are the level-0 kinds (`kinds_low`);
* **cursor:** `CTreeExprParse.expr_ctreeKinds` with the proved receiver lemma
  `CTreeParseBack.recvOK`, so there is no premise. Then production `statement` runs through
  `statement_lit` for a `-`, `(` or integer head, or through `statement_ident` for a parameter
  head, whose next token is `;` or a binary operator (`ident_next`);
* **size bridge:** `CTree.csize c ≤ #(ctreeKinds 0 c)` (`csize_le_kinds`). So the fuel,
  `16 * csize + 18`, is within `StmtRT`'s per-token bound, and the module parser's own budget comes
  from the input size. There is no caller fuel anywhere.

**String and byte modules.** `SourceModule.SupportedStmt` includes `ctStmt t c`, so
`parseString_render_module` and `parseBytes_render_module` cover bodies mixing constant-tree
statements with the other families.

**Bounds.**
* No calls or blocks inside a constant tree (`CExpr`, `BTree` and `STree` cover those).
* No float, boolean or string literals.
* A source round trip, not name resolution: parameter names are spelled and re-read, never
  checked for declaration or type.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt

open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Every constant tree** is a function-body statement. -/
theorem stmtRT_ct (t : Silmaril.Wasm.IntType) (c : CTree t) :
    FnBodyRoundTrip.StmtRT (ctStmt t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeStmt.stmtRT_ct c

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt
