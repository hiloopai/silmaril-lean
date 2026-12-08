module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprText

/-! # Expressions composing operators and calls: render, lex, and the source round trip

This is the text level of `CExprParse` (#9823). `CExpr` composes generated names, callee names,
integer literals of every `i32`/`i64` bit pattern, every integer binary operator (rotations as
`a.rotl(b)`, a literal receiver as `(5).rotl(b)`), calls with any `CExpr` arguments and empty
calls `f_j()`, nested arbitrarily.

* **`render_c`**: production `Render.expr n p e.wax` prints exactly `e.text p`, at every level
  `p ≤ 13` (`pPostfix`) and every indentation `n`.
* **`seg_c`**: production `Lex.run` reads `e.text p` as exactly `e.kinds p` (`p ≤ 13`), at any
  scalar index, when the next scalar is a space, `)`, `;` or `,`, or `.` after a text that does
  not end in literal digits (`CExpr.endsLit`). The proof is a mutual structural induction over
  expressions and argument tails. It reuses read-only:
  * the name, operator, rotation and comma steps of `LexInt.Call` and `LexInt.OpTree`;
  * the literal leaf steps `KTreeLex.seg_leafK` (also before `,`) and `CTree.seg_recv`.
* **`size_le_kinds`, the size bridge, proved:** `e.size ≤ (e.kinds p).length`. A statement's
  cursor fuel, `64 * e.size + 8`, is therefore within `StmtRT`'s per-token bound. The module
  parser's own budget comes from the input size, so the statement reads always fit it. There is
  no caller fuel anywhere.
* **`stmtRT_e e : StmtRT (eStmt e)`**: every `CExpr` is a #9770 body statement:
  * the render is `Render.stmts 1`;
  * the lexer is `seg_c` before `;`;
  * the cursor is #9823's `frun_expr_c` through production `statement`, with an identifier
    head, or a `(`, `-` or integer head (`statement_lit`).

**String and byte statements.** Through `FnBodyRoundTrip.fieldRT_fn` and
`parseString_render_mixedFn` / `parseBytes_render_mixedFn`, modules of any number of functions
round-trip through production `Render.render`, `lex` and `parseString` (= `parseBytes` on the
UTF-8), up to `relocModule Loc.dummy`. Their bodies are any non-empty mix of `CExpr`, `GStmt`,
`GenCall`, `BTree` and `if` statements.

**Bounds.**
* Calls take any number of arguments, `f_j()` included.
* Integer literals only: no float, boolean or string literals. No blocks (`BTree` covers them).
* A source round trip, not name resolution: callees and names are spelled and re-read, never
  checked for declaration, arity or type.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- Production `Render.expr` prints an expression as `CExpr.text`. -/
theorem render_c (e : CExpr) (n p : Nat) (hp : p ≤ 13) :
    Render.expr n p e.wax = .ok (String.ofList (e.text p)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.render_c e n p hp

/-- Production `Lex.run` reads `e.text p` as `e.kinds p` before a space, `)`, `;` or `,`, and
before `.` when the text does not end in literal digits. -/
theorem seg_c (p : Nat) (e : CExpr) {src : LexSource} {pre post : List Char} {c : Char}
    (hp : p ≤ 13) (h : src.chars.toList = pre ++ e.text p ++ c :: post)
    (hc : c = ' ' ∨ c = ')' ∨ c = '.' ∨ c = ';' ∨ c = ',')
    (hd : c = '.' → e.endsLit p = false) :
    ∃ m, RunSeg src pre.length (pre.length + (e.text p).length) m (e.kinds p) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.seg_c p e hp h hc hd

/-- **The size bridge**: at most one node per token. -/
theorem size_le_kinds (p : Nat) (e : CExpr) : e.size ≤ (e.kinds p).length :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.size_le_kinds p e

/-- **Every expression composing literals, operators and calls** is a function-body
statement. -/
theorem stmtRT_e (e : CExpr) : StmtRT (eStmt e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.stmtRT_e e

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
