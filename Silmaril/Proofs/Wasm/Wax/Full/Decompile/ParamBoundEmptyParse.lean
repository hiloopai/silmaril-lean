module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.BoundEmpty.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundEmpty
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeModuleRender

@[expose] public section

/-! # Proofs: render, lex and parse the two-parameter `run` module with an empty body

* `render_boundEmpty`: production `Render.render (boundModuleAst T [])` is `boundEmptyText T`.
* `parseString_render_boundEmpty`: with `BoundEmpty.lex_boundEmpty` and #8818's
  `parseTokens_bstmts` on the empty statement list.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundEmptyParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

set_option linter.unusedSimpArgs false in
theorem render_boundEmpty (t : Silmaril.Wasm.IntType) :
    Render.render (boundModuleAst t []) = .ok (boundEmptyText t) := by
  have hr := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.stringLit_run_chars
  cases t <;>
  simp [Render.render, boundModuleAst, Render.field, Convert.L, Located.noLoc,
    Convert.ident, Convert.stringAttr, Render.attributes, Render.attr,
    Render.subType, Render.funcType, Render.valType, Render.braced, Render.stmts, Render.indent,
    Convert.numType, Render.resultType, bind, Except.bind, pure, Except.pure,
    toString, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr, Render.desc, typeName_zero,
    funcName_zero, Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_zero,
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_one, boundEmptyText] <;>
  (rw [← String.toList_inj]; simp [hr])

theorem parseString_render_boundEmpty (t : Silmaril.Wasm.IntType) :
    ∃ s p, Render.render (boundModuleAst t []) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst t [] := by
  obtain ⟨ts, hl, hk⟩ := Silmaril.Proofs.Wasm.Wax.Full.LexInt.BoundEmpty.lex_boundEmpty t
  obtain ⟨p, hp, hrel⟩ := parseTokens_bstmts (t := t) [] (by simpa [bodyKinds] using hk)
  exact ⟨_, p, render_boundEmpty t, by simp only [parseString, parseBytes, hl, hp],
    by simpa using hrel⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundEmptyParse
