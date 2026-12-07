module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockSource

@[expose] public section

/-! # Source prefix of `ETree` modules with blocks in operand position

For every `BTree` `e` without rotations (`BTree.NoRot`, `EBlock.Defs`), the one-function
`ETree` module `bMod t e` goes through three production stages:
1. production `Convert.decompile` returns `bAst t e` (`decompile_b`). This is the two-parameter
   `run` module whose body is the one statement `e` (`ast_b`);
2. production `Render.render` prints it. A block prints as `do T {`, then its body statement on
   its own indented line, then `}`. It has no parentheses of its own;
3. production `parseString` reads the text back to a module `SameUpToLoc` that AST
   (`sourcePrefix_noRot`, and `roundTrip_sourcePrefix_noRot` through `RoundTrip.sourcePrefix`).

**Remaining bounds:**
* one integer type `t` for the parameters, every operator and every block;
* the leaves `x_0`, `x_1`, integer binary operators and value-typed blocks only;
* no rotations (`NoRot`). They print as method calls (`a.rotl(b)`), and `BTree.text` does not
  cover that form.

Blocks may appear anywhere else:
* as either operand of an operator. A right operand may be a bare block, or be headed by one;
* at the head of any operator chain. The body statement is then parenthesized, as
  `Render.stmts` prints it;
* nested inside other blocks;
* as a whole block body, or as the whole function body. Production `stmtList` reads a bare
  `do T { … };` as a block item followed by `;`.

The first, more restricted statements are kept as corollaries (`sourcePrefix_b`,
`roundTrip_sourcePrefix_b`). They take `BTree.Ok` (no rotations, no right operand led by a
block) and a body that is not a bare block.

**Parser seam.** The proof reuses the parser lane's public cursors, read-only:
* `BlockOperandParse.operand_block` and `exprTail_kind` (#9429);
* `ExprTailKind.frun_exprTail_items_any` (#9433). It is the operator loop with operands at any
  reported kind, so a block-headed right operand needs no kind fact;
* `BlockParse.blockInstr_do_typed`, `StmtBlockParse.stmtList_blk` and `BlkSeq`;
* `CTreeLeafParse.operand_paren_any` and `exprTail_stops_at`;
* the module shell: `render_boundModule`, `lex_boundStmtModule`, and
  `BoundBlkParse.parseTokens_boundBlk` (#9432) for a `BlkSeq` body.

**Not claimed.** The other `ETree` constructors (literals, floats, comparisons, `eqz`, `select`,
unary operators, calls, `if`) and multi-function modules are not covered. This is a structural
claim about text. A successful parse-back is not elaboration, lowering, compilation, byte
recovery or a semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the block subprofile's module, with no hypotheses. -/
theorem decompile_b (t : Silmaril.Wasm.IntType) (e : BTree) :
    Convert.decompile (bMod t e) = .ok (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.decompile_b t e

/-- The AST is the two-parameter `run` module whose body is the one statement `e`. -/
theorem ast_b (t : Silmaril.Wasm.IntType) (e : BTree) : bAst t e = boundModuleAst t [e.wax t] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.ast_b t e

/-- **Decompile, render, parse**, under the one remaining bound, no rotations: production's
three stages, ending `SameUpToLoc` the decompiled AST. Blocks may be right operands, and the
body may be a bare block. -/
theorem sourcePrefix_noRot (t : Silmaril.Wasm.IntType) (e : BTree) (hr : e.NoRot = true) :
    ∃ str p, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.sourcePrefix_b t e hr

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_noRot (t : Silmaril.Wasm.IntType) (e : BTree)
    (hr : e.NoRot = true) :
    ∃ p, RoundTrip.sourcePrefix (bMod t e) = .ok p ∧ SameUpToLoc p (bAst t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.roundTrip_sourcePrefix_b t e hr

/-- `Ok` (the first, more restricted bound) implies `NoRot`. -/
theorem BTree.noRot_of_ok (e : BTree) (h : e.Ok = true) : e.NoRot = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.noRot_of_ok e h

/-- **Decompile, render, parse** under the first bounds (`Ok`, and a body that is not a bare
block). A corollary of `sourcePrefix_noRot`. -/
theorem sourcePrefix_b (t : Silmaril.Wasm.IntType) (e : BTree) (hok : e.Ok = true)
    (_hnb : e.isBlk = false) :
    ∃ str p, Convert.decompile (bMod t e) = .ok (bAst t e) ∧
      Render.render (bAst t e) = .ok str ∧
      parseString str = .ok p ∧ SameUpToLoc p (bAst t e) :=
  sourcePrefix_noRot t e (e.noRot_of_ok hok)

/-- **The same through production's `RoundTrip.sourcePrefix`.** -/
theorem roundTrip_sourcePrefix_b (t : Silmaril.Wasm.IntType) (e : BTree) (hok : e.Ok = true)
    (_hnb : e.isBlk = false) :
    ∃ p, RoundTrip.sourcePrefix (bMod t e) = .ok p ∧ SameUpToLoc p (bAst t e) :=
  roundTrip_sourcePrefix_noRot t e (e.noRot_of_ok hok)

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

/-- `x_0 - do i64 { x_1 * x_0; }`: a bare block as an operator's right operand. -/
def bRight : BTree :=
  .bin .sub (.local 0) (.blk (.bin .mul (.local 1) (.local 0)))

/-- **Kernel-checked representative: a block as a right operand.** It is outside the first
bounds (`Ok` fails). The body statement prints as
```
    x_0 - do i64 {
        x_1 * x_0;
    };
```
and production `RoundTrip.sourcePrefix` reads the rendered module back `SameUpToLoc` the
decompiled AST. -/
theorem bRight_sourcePrefix :
    bRight.Ok = false ∧
    bRight.stmtText .i64 1 = "x_0 - do i64 {\n        x_1 * x_0;\n    }".toList ∧
    ∃ p, RoundTrip.sourcePrefix (bMod .i64 bRight) = .ok p ∧ SameUpToLoc p (bAst .i64 bRight) :=
  ⟨by decide, by
    simp [bRight, BTree.stmtText, BTree.swb, BTree.isBlk, BTree.text, bIndent, binLvl,
      LexInt.binSpell, tyName, Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList',
      Nat.toDigits_of_lt_base], roundTrip_sourcePrefix_noRot .i64 bRight (by decide)⟩

/-- `do i32 { x_0 + x_1; }`: a bare block as the whole function body. -/
def bBody : BTree :=
  .blk (.bin .add (.local 0) (.local 1))

/-- **Kernel-checked representative: a bare block as the function body.** It is outside the
first bounds (`isBlk` holds). The body statement prints as
```
    do i32 {
        x_0 + x_1;
    };
```
which production `stmtList` reads as a block item followed by `;`, and production
`RoundTrip.sourcePrefix` reads the rendered module back `SameUpToLoc` the decompiled AST. -/
theorem bBody_sourcePrefix :
    bBody.isBlk = true ∧
    bBody.stmtText .i32 1 = "do i32 {\n        x_0 + x_1;\n    }".toList ∧
    ∃ p, RoundTrip.sourcePrefix (bMod .i32 bBody) = .ok p ∧ SameUpToLoc p (bAst .i32 bBody) :=
  ⟨rfl, by
    simp [bBody, BTree.stmtText, BTree.swb, BTree.isBlk, BTree.text, bIndent, binLvl,
      LexInt.binSpell, tyName, Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList',
      Nat.toDigits_of_lt_base], roundTrip_sourcePrefix_noRot .i32 bBody (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
