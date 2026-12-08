module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopParse

/-! # Production parse of the `IteTop` module's tokens (I1, parser part)

The `IteTop` model's body is the one statement `iWax c a b`, i.e.
`if C => i32 { A; } else { B; }` over `BTree` parts.

* `parseTokens_i`, **the I1 parser deliverable**: suppose
  `ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi])`. Then production
  `parseTokens ts` returns a module relocating to `boundModuleAst .i32 [iWax c a b]`. `ast_i`
  identifies that module with `iAst c a b`.
  * **Token boundary:** 30dccb84's `iStmtKinds c a b` (`IteSourceLex.Defs`, #9524), imported and
    not redefined.
  * **Trees:** every tree triple. There is no `NoRot` premise, since the `BTree` reads
    (`EBlockParse.frun_b` and #9521's `frun_expr_bTree_ext`) cover every tree. The end-to-end
    lowering and `compileWat` statements keep their own `iNoRot` premise.

**Proof** (proof module, internal helpers):
* The `if` is `BlockParse.blockInstr_if_typed` at `T = i32`.
* The condition is `frun_expr_bTree_ext` up to `=>`. Its level-2 kinds equal level 0
  (`kinds_low`).
* Each branch is one `BTree` statement before `;`: `BlkSeq.blockSemi` for a bare block, otherwise
  `EBlockParse.stmt_seq`, then `StmtBlockParse.stmtList_blk`.
* The body is a `BlkSeq.blockSemi`, and the module shell is `BoundBlkParse.parseTokens_boundBlk`.

**Bounds.** Token level only: there is no lexer or render statement (those are #9524) and no
`sourcePrefix` composition. No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The I1 parser deliverable**: production `parseTokens` on the token kinds of the `IteTop`
module (`iStmtKinds`, #9524), for every tree triple. -/
theorem parseTokens_i {ts : Array LToken} (c a b : BTree)
    (h : ts.toList.map (·.tok) = boundModKinds .i32 (iStmtKinds c a b ++ [.semi])) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = boundModuleAst .i32 [iWax c a b] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse.parseTokens_ite c a b h

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse
