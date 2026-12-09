module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Proofs: production render of the constant-tree module

This follows the lexer lane's `render_treeAst` for the operator-tree module:

* the expression is `render_ctree` at statement level;
* a constant-tree expression never starts with a block (`startsWithBlock_cwax`), so the statement
  gets no extra parentheses;
* the fixed fields close by unfolding the renderer.

`ctreeText_toC` relates the text to the lexer lane's `treeText` on constant-free trees. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem isBlockLike_cwax {t : Silmaril.Wasm.IntType} : ∀ c : CTree t, Render.isBlockLike c.wax = false
  | .param _ => rfl
  | .lit b => by
    cases t
    · show Render.isBlockLike (signed _ _) = false; unfold signed; split <;> rfl
    · rfl
  | .bin o _ _ => by cases o <;> rfl

theorem startsWithBlock_cwax {t : Silmaril.Wasm.IntType} : ∀ c : CTree t, Render.startsWithBlock c.wax = false
  | .param _ => rfl
  | .lit b => by
    cases t
    · show Render.startsWithBlock (signed _ _) = false; unfold signed; split <;> rfl
    · show Render.startsWithBlock (ascribed _ (signed _ _)) = false
      unfold ascribed signed; split <;> rfl
  | .bin o a _ => by
    have ha := startsWithBlock_cwax a
    have hb := isBlockLike_cwax a
    cases o <;>
    simp [CTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.method, Render.startsWithBlock, ha, hb] <;> rfl

theorem stringLit_run_chars :
    (Render.stringLit "run".toByteArray.toList).toList = ['"', 'r', 'u', 'n', '"'] := by
  rw [stringLit_run]; rfl

set_option linter.unusedSimpArgs false in
theorem render_ctreeAst (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Render.render (ctreeAst t c) = .ok (String.ofList (ctreeText t c)) := by
  have hb := render_ctree 1 c Render.pStmt
  have hr := stringLit_run_chars
  cases t <;>
  simp [Render.render, ctreeAst, Render.field, Convert.L, Located.noLoc,
    Convert.ident, Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, Render.stmts, Render.indent,
    hb, Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, startsWithBlock_cwax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr,
    Render.desc, typeName_zero, funcName_zero,
    Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.localName_zero,
    Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.localName_one, ctreeText,
    modPrefix] <;>
  (rw [← String.toList_inj]; simp [hr])


theorem opText_stmt : ∀ e : OpTree, opText Render.pStmt e = opText 0 e
  | .param _ => rfl
  | .bin o _ _ => by
    have h1 : ¬ binLvl o < Render.pStmt := by cases o <;> simp [binLvl, Render.pStmt]
    have h2 : ¬ binLvl o < 0 := by omega
    simp only [opText, h1, h2, ↓reduceIte]

theorem ctreeText_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeText t e.toC = treeText t e := by
  simp only [ctreeText, treeText, text_toC, opText_stmt]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender
