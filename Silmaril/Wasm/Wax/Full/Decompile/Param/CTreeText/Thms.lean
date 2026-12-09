module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeText

@[expose] public section

/-! # Production render of every operator tree with constant leaves

For every integer type, every tree `c : CTree t` and every precedence `p`, production
`Render.expr n p c.wax` succeeds with the text `CTree.text p c` (`render_ctree`). This is a total
render theorem for the constant-tree family's expressions. It covers:

* parameters and constants of every bit pattern;
* all fifteen operators;
* rotations with constant or non-constant receivers.

`text_toC` shows the model agrees with the lexer lane's `LexInt.opText` on the constant-free
trees.

The surrounding module's render is `render_ctreeAst` (`CTreeModuleRender`). Not claimed: lexing,
parse-back, resolve, lowering, or bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **Total render of a constant tree**: production render prints `CTree.text p c`. -/
theorem render_ctree (n : Nat) {t : Silmaril.Wasm.IntType} (c : CTree t) (p : Nat) :
    Render.expr n p c.wax = .ok (String.ofList (c.text p)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeText.render_ctree n c p

/-- On constant-free trees the model is the lexer lane's `opText`. -/
theorem text_toC {t : Silmaril.Wasm.IntType} (e : OpTree) (p : Nat) :
    (e.toC : CTree t).text p = opText p e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeText.text_toC e p

end Silmaril.Wasm.Wax.Full.Decompile.Param
