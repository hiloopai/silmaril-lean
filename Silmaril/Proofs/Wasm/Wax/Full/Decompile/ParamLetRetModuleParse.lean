module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.LetRet.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCallModuleParse

@[expose] public section

/-! # Proofs: render, lex and parse the two-parameter `let` / `return` module

* `stmts_letRet`: production `Render.stmts` prints `letRetWax T e` as the statement run of
  `letStmt T e` and `retStmt`.
* `render_letRet`: the module text, through `CallModuleParse.render_boundModule`.
* `lex_letRet`: `StmtRun.lex_boundStmtModule`, with `letRetKinds` (`letRetKinds_eq`).
* `parseString_render_letRet`: with `BoundBodyParse.parseTokens_letRet`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LetRetModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem letRetKinds_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    letRetKinds t e = stmtsKinds (letStmt t e) [retStmt] ++ [.semi] := by
  simp [letRetKinds, stmtsKinds, letStmt, retStmt]

set_option linter.unusedSimpArgs false in
theorem stmts_letRet (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Render.stmts 1 (letRetWax t e) = .ok ("    " ++ String.ofList
      (stmtsLit (letStmt t e) [retStmt] ++ [';', '\n'])) := by
  have hb := Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree 1 e Render.pAssign
  rw [Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.opText_low (by decide)] at hb
  cases t <;>
  simp [letRetWax, Render.stmts, Render.expr, Render.desc, Convert.mk, Instr.noLoc, Instr.ofDesc,
    Convert.ident, Convert.L, Located.noLoc, Render.valType, Convert.numType, hb, bind,
    Except.bind, pure, Except.pure, Render.startsWithBlock, Render.paren, Render.pStmt,
    Render.indent, Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet.localName_two] <;>
  (rw [← String.toList_inj]; simp [stmtsLit, letStmt, retStmt, letPre])

theorem render_letRet (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Render.render (boundModuleAst t (letRetWax t e)) = .ok (String.ofList
      ((modPrefix t).toList ++ stmtsLit (letStmt t e) [retStmt] ++ ";\n}\n".toList)) := by
  rw [CallModuleParse.render_boundModule t _ _ (stmts_letRet t e)]
  congr 1
  rw [← String.toList_inj]
  simp

theorem lex_letRet (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ ts, lex (String.ofList ((modPrefix t).toList ++ stmtsLit (letStmt t e) [retStmt] ++
        ";\n}\n".toList)).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds t (letRetKinds t e) := by
  rw [letRetKinds_eq]
  exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun.lex_boundStmtModule t _ _
    (Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet.stmtLex_let t e)
    (by simpa using Silmaril.Proofs.Wasm.Wax.Full.LexInt.LetRet.stmtLex_ret)

theorem parseString_render_letRet (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ s p, Render.render (boundModuleAst t (letRetWax t e)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t (letRetWax t e) := by
  obtain ⟨ts, hl, hk⟩ := lex_letRet t e
  obtain ⟨p, hp, hrel⟩ := parseTokens_letRet e hk
  exact ⟨_, p, render_letRet t e, by simp only [parseString, parseBytes, hl, hp], hrel⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LetRetModuleParse
