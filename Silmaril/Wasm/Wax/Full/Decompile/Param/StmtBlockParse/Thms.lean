module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtBlockParse

/-! # `stmtList` with block instructions, and the nested `do` fixture

* `stmtList_blk`: production `stmtList ts (n + 1)` reads a whole `BlkSeq` before `}`, returning
  exactly its items. A `BlkSeq` interleaves:
  * `;`-terminated statements;
  * block instructions followed by `;` (the `;` becomes an empty item that `processStmts` drops);
  * block instructions followed directly by a token that neither continues an expression nor is
    `;`.

  This is the block-instruction branch of `stmtList`, with and without a semicolon.
* `nested_do`: the nested fixture `do { do { a; }; b; }` as a kernel theorem. At any cursor,
  token locations and suffix, production `blockInstr` reads it as the nested `.block` tree. It
  composes `BlockParse.blockInstr_do`, `blockInstr_do_seq` and `stmtList_blk`.

Not covered here:
* a block followed by an expression continuation such as `do { … }.x`. That is the
  `continuesOnly` branch, which continues into `exprTail`.
* `#` hints and `#[if]` groups inside a run;
* labels, block types, `loop`, `while`, `if` and `try`.

This is parsing only, with no change to parser behavior.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **Statement lists with block instructions**: production `stmtList` reads a whole `BlkSeq`
before `}`. -/
theorem stmtList_blk {ts : Array LToken} {n i j : Nat} {es : List (Instr Loc)} {bs : List Bool}
    {r : List Token} (hs : BlkSeq ts n i es bs j) (hr : (KL ts).drop j = .rbrace :: r) :
    frun (stmtList ts (n + 1)) i = .ok (es, j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.frun_stmtList_blk hs hr

/-- **The nested `do` fixture**: `do { do { a; }; b; }`, at any cursor, locations and suffix. -/
theorem nested_do {ts : Array LToken} {k i : Nat} {a b : String} {r : List Token}
    (h : (KL ts).drop i = [.do_, .lbrace, .do_, .lbrace, .ident a, .semi, .rbrace, .semi,
      .ident b, .semi, .rbrace] ++ r) :
    ∃ la lb lb₁ l₁ lo lo', frun (blockInstr ts (k + 10)) i =
      .ok (mkI (.block none { params := [], results := [] }
        ⟨[mkI (.block none { params := [], results := [] }
            ⟨[mkI (.get ⟨a, la⟩) la], lb₁⟩) l₁,
          mkI (.get ⟨b, lb⟩) lb], lo⟩) lo', i + 11) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.frun_nested_do h

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse
