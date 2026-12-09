module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeModuleRender

@[expose] public section

/-! # Production render of every constant-tree module

For every integer type and every tree `c : CTree t`, the production `Render.render` prints
`ctreeAst t c` as `ctreeText t c`. That is the fixed module text around the expression model
`CTree.text` (`render_ctreeAst`). Composed with the merged `decompile_ctreeMod`, production decompile
followed by render of `treeMod t c.code` is that text (`decompile_render_ctreeMod`). On constant-free trees, the text is the lexer lane's
`LexInt.treeText` (`ctreeText_toC`).

Not claimed: lexing, parse-back, resolve, lowering, or bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **Render of the constant-tree module.** -/
theorem render_ctreeAst (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Render.render (ctreeAst t c) = .ok (String.ofList (ctreeText t c)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.render_ctreeAst t c

/-- **Decompile, then render**: the production source text of every constant-tree module. -/
theorem decompile_render_ctreeMod (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (Convert.decompile (treeMod t c.code) >>= fun a =>
      (Render.render a).mapError Convert.DecompileError.outOfDomain) =
      .ok (String.ofList (ctreeText t c)) := by
  rw [decompile_ctreeMod]; exact congrArg (Except.mapError _) (render_ctreeAst t c)

/-- On constant-free trees the module text is the lexer lane's `treeText`. -/
theorem ctreeText_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeText t e.toC = treeText t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.ctreeText_toC t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
