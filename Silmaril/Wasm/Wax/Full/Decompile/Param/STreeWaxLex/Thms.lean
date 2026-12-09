module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamSTreeWaxLex

@[expose] public section

/-! # Production tokenization of nested `STree` source

Lexing follows the rendered expression by structural recursion, at any source offset and
indentation. Each recursive step uses the actual follower supplied by the source template.
The statement theorem preserves the additional parentheses around block-headed operators.
The canonical `run` module uses the shared statement lexer. The parser can consume the kinds
below independently of locations and without a lexer step-count hypothesis.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- An expression reads as its kinds before space, `)`, `.`, or `;`, at any offset. -/
theorem seg_stExpr (e : STree) (n p : Nat) {src : LexSource}
    {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ e.text n p ++ c :: post) (hc : ExprFollow c) :
    ∃ m, RunSeg src pre.length (pre.length + (e.text n p).length) m (e.kinds p) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.seg_stExpr e n p h hc

/-- A statement reads as its kinds before `;`, at any offset. -/
theorem seg_stStmt (e : STree) (n : Nat) {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ e.stmtText n ++ ';' :: post) :
    ∃ m, RunSeg src pre.length (pre.length + (e.stmtText n).length) m e.stmtKinds :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.seg_stStmt e n h

/-- The `STree` statement satisfies the shared lexer contract at any indentation. -/
theorem stmtLex_st (e : STree) (n : Nat) : StmtLex ⟨e.stmtText n, e.stmtKinds⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.stmtLex_st e n

/-- The exact kinds of the canonical rendered module under production `lex`. -/
theorem lex_stModule (e : STree) :
    ∃ ts, lex (stModuleText e).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds .i32 (e.stmtKinds ++ [.semi]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.lex_stModule e

end Silmaril.Wasm.Wax.Full.Decompile.Param
