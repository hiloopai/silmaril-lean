module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLower.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms

@[expose] public section

/-! # Proofs: production `compileWat` on the constant-tree family

* `occInstr_cwax`, `occModule_ctreeAst`: the constant-tree AST has no conditions, by induction on
  the tree. Parameters and operators are as in `OpTreeCompileWat`. A constant is a literal under
  an optional unary minus and, at `i64`, a type ascription.
* `parse_render_ctreeAst_of`: the parse premise `Task.parseCTree t c`, applied to the tokens that
  the production lexer reads from the rendered source (`LexInt.renderLex_ctree`), gives a parse
  `p` of that source, equal to `ctreeAst t c` up to locations.
* `compileWat_mode_render_ctreeAst_of`: the shared seam `compileWat_mode_of_parse_lower`, with the
  lowering premise `Task.lowerCTree t c` at that `p` and #8831's exact rendering.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Conditions

theorem occInstr_cwax {t : Silmaril.Wasm.IntType} : ∀ c : CTree t, occInstr c.wax = []
  | .param k => by
    simp [CTree.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .lit b => by
    cases t <;> simp only [CTree.wax, litWax, signed, ascribed] <;> split <;>
      simp [Convert.mk, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  | .bin o a b => by
    simp only [CTree.wax, binBody]
    split <;> simp [Convert.mk, Convert.method, Instr.noLoc, Instr.ofDesc, occInstr, occDesc,
      occInstrs, occInstr_cwax a, occInstr_cwax b]

theorem occModule_ctreeAst (t : Silmaril.Wasm.IntType) (c : CTree t) :
    occModule (ctreeAst t c) = [] := by
  simp [ctreeAst, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occInstr_cwax, occAttrs, occAttr, Convert.stringAttr,
    occOptInstr, Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]

theorem parse_render_ctreeAst_of (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) :
    ∃ s p, Render.render (ctreeAst t c) = .ok s ∧ parseString s = .ok p ∧
      SameUpToLoc p (ctreeAst t c) := by
  obtain ⟨s, ts, hr, hl, hk⟩ := LexInt.renderLex_ctree t c
  obtain ⟨p, hp, hsame⟩ := hP ts hk
  exact ⟨s, p, hr, by simp only [parseString, parseBytes, hl, hp], hsame⟩

theorem renderModule_mode_ctreeLowered (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule mode (ctreeLowered t c) = .ok (ctreeWaxText t c) := by
  have hp := renderModule_ctreeLowered_eq t c
  cases mode with
  | plain => exact hp
  | wax =>
    refine renderModule_wax_of_plain (preLayout_ctreeLowered t c) ?_ hp
    intro d f hf
    simp only [ctreeLowered, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> rfl

theorem compileWat_mode_render_ctreeAst_of (mode : Wat.Mode) (t : Silmaril.Wasm.IntType) (c : CTree t)
    (hP : Task.parseCTree t c) (hL : Task.lowerCTree t c) :
    ∃ s, Render.render (ctreeAst t c) = .ok s ∧
      Pipeline.compileWat {} mode s.toUTF8 = .ok (ctreeWaxText t c) := by
  obtain ⟨s, p, hr, hp, hsame⟩ := parse_render_ctreeAst_of t c hP
  refine ⟨s, hr, ?_⟩
  rw [compileWat_mode_of_parse_lower mode hp (openConds_of_sameUpToLoc hsame (occModule_ctreeAst t c))
    (hL p hsame), renderModule_mode_ctreeLowered]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeCompileWat
