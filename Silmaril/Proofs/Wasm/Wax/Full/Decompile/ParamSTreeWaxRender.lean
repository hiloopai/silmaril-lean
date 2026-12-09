module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxRender

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

private theorem isBlockLike_wax (e : STree) : Render.isBlockLike e.wax = e.isBlockLike := by
  cases e with
  | «local» | blk | ite => rfl
  | bin o _ _ => cases o <;> rfl

private theorem startsWithBlock_wax : ∀ e : STree,
    Render.startsWithBlock e.wax = e.startsWithBlock
  | .local _ | .blk _ | .ite .. => rfl
  | .bin o a b => by
    have ha := startsWithBlock_wax a
    have hb := isBlockLike_wax a
    cases o <;> simp_all [STree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.startsWithBlock, STree.startsWithBlock, Convert.method, Render.isBlockLike]

private theorem isIntLit_wax (e : STree) : Render.isIntLit e.wax = false := by
  cases e with
  | «local» | blk | ite => rfl
  | bin o _ _ => cases o <;> rfl

private theorem stmt_of_expr (e : STree) (n : Nat)
    (h : Render.expr n Render.pStmt e.wax = .ok (String.ofList (e.text n 1))) :
    Render.stmts n [e.wax] = .ok (String.ofList (bIndent n ++ e.stmtText n ++ ";\n".toList)) := by
  simp only [Render.stmts, h, startsWithBlock_wax, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq]
  rw [← String.toList_inj]
  unfold STree.stmtText stParen
  split <;> simp [Render.indent, bIndent, toString]

private theorem braced_line (n : Nat) (cs : List Char) :
    Render.braced n (String.ofList (bIndent (n + 1) ++ cs ++ ";\n".toList)) =
      String.ofList (stBraced n cs) := by
  have h : String.ofList (bIndent (n + 1) ++ cs ++ ";\n".toList) ≠ "" := by
    rw [ne_eq, ← String.toList_inj]
    simp
  rw [Render.braced, ite_eq_right (fun h' => h (String.isEmpty_iff.mp h'))]
  rw [← String.toList_inj]
  simp [stBraced, Render.indent, bIndent]

set_option linter.unusedSimpArgs false in
theorem render_expr : ∀ (e : STree) (n p : Nat),
    Render.expr n p e.wax = .ok (String.ofList (e.text n p))
  | .local _, _, _ => by
    simp [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Convert.L,
      Located.noLoc, Render.expr, Render.desc, STree.text, pure, Except.pure]
  | .bin o a b, n, p => by
    have ha := render_expr a n
    have hb := render_expr b n
    have hia := isIntLit_wax a
    cases o <;> (try (rename_i s; cases s)) <;>
      simp [STree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, Instr.ofDesc,
        Convert.ident, Located.noLoc, Convert.L, Convert.method, Render.expr, Render.desc,
        ha, hb, Render.binOp, Render.exprs, bind, Except.bind, pure, Except.pure,
        Convert.signage, Render.signage, Render.pAdd, Render.pMul, Render.pCmp, Render.pShift,
        Render.pAnd, Render.pOr, Render.pXor, Render.pPostfix, Render.pAssign, STree.text,
        binLvl, isRot, LexInt.binSpell, rotName, Render.paren, stParen, toString, hia] <;>
      (rw [← String.toList_inj]; split <;> rename_i hp <;> simp [hp])
  | .blk e, n, _ => by
    have he := stmt_of_expr e (n + 1) (render_expr e (n + 1) Render.pStmt)
    simp only [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, Render.expr,
      Render.desc, Render.blockType, Convert.numType, Render.valType, Render.desc.label, he,
      bind, Except.bind, pure, Except.pure, STree.text, STree.stmtText, braced_line, toString,
      Option.map, Option.getD, Except.ok.injEq]
    rw [← String.toList_inj]
    simp
  | .ite c a b, n, _ => by
    have hc := render_expr c n 2
    have ha := stmt_of_expr a (n + 1) (render_expr a (n + 1) Render.pStmt)
    have hb := stmt_of_expr b (n + 1) (render_expr b (n + 1) Render.pStmt)
    simp only [STree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.L, Located.noLoc, Render.expr,
      Render.desc, Render.blockType, Convert.numType, Render.valType, Render.desc.label, hc, ha, hb,
      Render.pAssign, bind, Except.bind, pure, Except.pure, STree.text, STree.stmtText, braced_line,
      toString, Option.map, Option.getD, Except.ok.injEq]
    rw [← String.toList_inj]
    simp [List.append_assoc]

theorem render_stmt (e : STree) (n : Nat) :
    Render.stmts n [e.wax] = .ok (String.ofList (bIndent n ++ e.stmtText n ++ ";\n".toList)) :=
  stmt_of_expr e n (render_expr e n Render.pStmt)

set_option linter.unusedSimpArgs false in
theorem render_module (e : STree) :
    Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) := by
  have h : String.ofList (bIndent 1 ++ e.stmtText 1 ++ ";\n".toList) ≠ "" := by
    rw [ne_eq, ← String.toList_inj]
    simp
  have h0 : Convert.localName 0 = "x_0" := by
    simp [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
    rfl
  have h1 : Convert.localName 1 = "x_1" := by
    have digit : Nat.repr 1 = "1" := by
      simp only [Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 1 < 10 by decide),
        Nat.digitChar_eq_one.mpr rfl]
    simp only [Convert.localName, Nat.toString_eq_repr, digit]
    rfl
  have hr := Silmaril.Wasm.Wax.Full.Decompile.Param.stringLit_run
  simp [Render.render, boundModuleAst, Render.field, Convert.L, Located.noLoc, Convert.ident,
    Convert.stringAttr, Render.attributes, Render.attr, Render.subType, Render.funcType,
    Render.valType, Render.braced, render_stmt, h, Render.indent, Convert.numType,
    Render.resultType, bind, Except.bind, pure, Except.pure, toString, Convert.mk, Instr.noLoc,
    Instr.ofDesc, Render.expr, Render.desc, typeName_zero, funcName_zero, h0, h1, stModuleText,
    modPrefix, hr]
  rw [← String.toList_inj]
  simp [bIndent]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxRender
