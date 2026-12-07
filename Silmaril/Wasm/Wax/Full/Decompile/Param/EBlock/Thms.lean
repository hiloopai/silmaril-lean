module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockSource

@[expose] public section

/-! # Source prefix of `ETree` modules with blocks in operand position

For every `BTree` `e` within the bounds (`EBlock.Defs`), the one-function `ETree` module
`bMod t e` goes through three production stages:
1. production `Convert.decompile` returns `bAst t e` (`decompile_b`), the two-parameter `run`
   module whose body is the one statement `e` (`ast_b`);
2. production `Render.render` prints it. A block prints as `do T {`, its body statement on its
   own indented line, then `}`, with no parentheses of its own;
3. production `parseString` reads the text back to a module `SameUpToLoc` that AST
   (`sourcePrefix_b`, and `roundTrip_sourcePrefix_b` through `RoundTrip.sourcePrefix`).

**Hypotheses** (`BTree.Ok`, decidable, and the body condition):
* one integer type `t` for the parameters, every operator and every block;
* no rotations;
* no operator's right operand has a block as its leftmost atom;
* the function body is not itself a bare block (`e.isBlk = false`).

Blocks may otherwise appear anywhere: as the leftmost operand of any operator chain (the body
statement is then parenthesized, as `Render.stmts` prints it), nested inside other blocks, and as
a whole block body, where production `stmtList` reads a bare `do T { … };` item.

**Parser seam.** The proof reuses the parser lane's public cursors, read-only:
* `BlockOperandParse.operand_block`, `exprTail_kind` (`#9429`);
* `BlockParse.blockInstr_do_typed`, `StmtBlockParse.stmtList_blk` and `BlkSeq`;
* `CTreeLeafParse.operand_paren_any` and `exprTail_stops_at`;
* the shared operator loop `ExprLoop.frun_exprTail_items`;
* the module shell (`render_boundModule`, `lex_boundStmtModule`, `parseTokens_boundBody`).

**Not claimed.** The other `ETree` constructors (literals, floats, comparisons, `eqz`, `select`,
unary operators, calls, `if`) and multi-function modules are not covered. This is a structural
claim about text: a successful parse-back is not elaboration, lowering, compilation or a semantic
claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the block subprofile's module, with no hypotheses. -/
theorem decompile_b (t : Silmaril.Wasm.IntType) (e : BTree) :
    Convert.decompile (bMod t e) = .ok (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.decompile_b t e

/-- The AST is the two-parameter `run` module whose body is the one statement `e`. -/
theorem ast_b (t : Silmaril.Wasm.IntType) (e : BTree) : bAst t e = boundModuleAst t [e.wax t] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.ast_b t e

/-- **Decompile, render, parse**: production's three stages, ending `SameUpToLoc` the decompiled
AST. -/
theorem sourcePrefix_b (t : Silmaril.Wasm.IntType) (e : BTree) (hok : e.Ok = true)
    (hnb : e.isBlk = false) :
    ∃ str p, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.sourcePrefix_b t e hok hnb

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_b (t : Silmaril.Wasm.IntType) (e : BTree) (hok : e.Ok = true)
    (hnb : e.isBlk = false) :
    ∃ p, RoundTrip.sourcePrefix (bMod t e) = .ok p ∧ SameUpToLoc p (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.roundTrip_sourcePrefix_b t e hok hnb

/-! ## Kernel-checked representative -/

/-- `(do i32 { do i32 { x_0; }; } + x_1) * x_1`: a block as the leftmost operand of a
parenthesized subtree, whose body is a nested bare block. -/
def bRep : BTree :=
  .bin .mul (.bin .add (.blk (.blk (.local 0))) (.local 1)) (.local 1)

/-- **Kernel-checked representative.** The body statement prints as
```
    ((do i32 {
        do i32 {
            x_0;
        };
    } + x_1) * x_1);
```
and production `RoundTrip.sourcePrefix` reads the rendered module back `SameUpToLoc` the
decompiled AST. -/
theorem bRep_sourcePrefix :
    bRep.stmtText .i32 1 =
      "((do i32 {\n        do i32 {\n            x_0;\n        };\n    } + x_1) * x_1)".toList ∧
    ∃ p, RoundTrip.sourcePrefix (bMod .i32 bRep) = .ok p ∧ SameUpToLoc p (bAst .i32 bRep) :=
  ⟨by
    simp [bRep, BTree.stmtText, BTree.swb, BTree.isBlk, BTree.text, bIndent, binLvl,
      LexInt.binSpell, tyName, Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList',
      Nat.toDigits_of_lt_base], roundTrip_sourcePrefix_b .i32 bRep (by decide) (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
