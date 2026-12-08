module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopParse

/-! # Production parse of the `IteTop` module's tokens (I1, parser part)

The `IteTop` model's body is the one statement `iWax c a b`, i.e.
`if C => i32 { A; } else { B; }` over `BTree` parts. These theorems read its token kinds with
production `blockInstr` and `parseTokens`.

**Token boundary.** The window is 30dccb84's `iStmtKinds c a b` (`IteSourceLex.Defs`, #9524),
imported and not redefined. `blockInstr_ite` and `parseTokens_ite` state it unfolded;
`parseTokens_i` is the agreed form, over `iStmtKinds` (equal by `rfl`).

* `blockInstr_ite`: production `blockInstr ts (n + 64 * (c.size + a.size + b.size) + 23)` reads
  that window, at any cursor and whatever follows it, to an instruction relocating to
  `iWax c a b`.
  * The condition is `BTreeStopExt.frun_expr_bTree_ext` up to `=>` (#9521). Its level-2 kinds
    equal level 0 (`kinds_low`).
  * Each branch is one `BTree` statement before `;`. A bare block goes through `BlkSeq.blockSemi`;
    anything else is a statement.
  * The `if` itself is `BlockParse.blockInstr_if_typed` at `T = i32`.
* `parseTokens_i`, **the agreed I1 parser deliverable**: if
  `ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi])`, production
  `parseTokens ts` returns a module relocating to `boundModuleAst .i32 [iWax c a b]`. The premise
  `iNoRot c a b` is kept as agreed, for the pipeline's domain, but the proof does not use it.
* `parseTokens_ite`: the same, stated over the unfolded window. If the token kinds are
  `boundModKinds .i32 (window ++ [.semi])`, production
  `parseTokens` returns a module relocating to `boundModuleAst .i32 [iWax c a b]`. `ast_i`
  identifies that with `iAst c a b`. The shell is `BoundBlkParse.parseTokens_boundBlk`.

**Bounds.** Token level only: there is no lexer or render statement (those are #9524) and no
`sourcePrefix` composition. Neither theorem needs `NoRot`: the `BTree` reads (`EBlockParse.frun_b`
and #9521) cover every tree. The all-`i32`, `NoRot` domain of the end-to-end pipeline is
unchanged. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The `if` statement**, read by production `blockInstr`. -/
theorem blockInstr_ite {ts : Array LToken} (c a b : BTree) (n i : Nat) (r : List Token)
    (h : (KL ts).drop i = [Token.if_] ++ c.kinds .i32 2 ++
      [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++ a.stmtKinds .i32 ++
      [Token.semi, Token.rbrace, Token.else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, Token.rbrace] ++ r) :
    ∃ x, frun (blockInstr ts (n + 64 * (c.size + a.size + b.size) + 23)) i =
        .ok (x, i + ([Token.if_] ++ c.kinds .i32 2 ++
          [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++ a.stmtKinds .i32 ++
          [Token.semi, Token.rbrace, Token.else_, Token.lbrace] ++ b.stmtKinds .i32 ++
          [Token.semi, Token.rbrace]).length) ∧
      relocInstr Loc.dummy x = iWax c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse.blockInstr_ite c a b n i r h

/-- **The module**, from the token kinds of its `if` body statement and `;`. -/
theorem parseTokens_ite {ts : Array LToken} (c a b : BTree)
    (h : ts.toList.map (·.tok) = boundModKinds .i32 (([Token.if_] ++ c.kinds .i32 2 ++
      [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++ a.stmtKinds .i32 ++
      [Token.semi, Token.rbrace, Token.else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, Token.rbrace]) ++ [Token.semi])) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst .i32 [iWax c a b] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse.parseTokens_ite c a b h

/-- **The agreed I1 parser deliverable**, over `iStmtKinds` (#9524). The `iNoRot` premise records
the pipeline's domain; the parse holds without it. -/
theorem parseTokens_i {ts : Array LToken} (c a b : BTree) (_hr : iNoRot c a b = true)
    (h : ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi])) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst .i32 [iWax c a b] :=
  parseTokens_ite c a b h

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse
