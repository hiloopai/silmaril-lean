module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Two.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTwo

@[expose] public section

/-! # The production decompiler and renderer on two exported constant functions

For **every** pair of literals `b₁ b₂ : BitVec 32`:

* `decompile_twoConstI32`: the production `Convert.decompile` of `twoConstI32 b₁ b₂` returns
  `twoConstAst` over `Convert.intLit .i32 b₁` and `Convert.intLit .i32 b₂`. The order of
  everything is explicit in the statement:
  - one type field for type index 0, named `t_0`;
  - then the field of function 0, named `f_0`, typed `t_0` and exported `"a"`;
  - then the field of function 1, named `f_1`, typed `t_0` and exported `"b"`.

  The export check succeeds because the module's export order is this field order.
* `render_twoConstI32`: the production `Render.render` of that AST is `twoConstText` over the two
  literals' spellings `Literal.intSpelling b₁` and `Literal.intSpelling b₂`.

Names are the generated `t_0`, `f_0` and `f_1`. The name section is not read. Equality is on the
AST, with every location `Loc.dummy`, and on the rendered text. Not covered: parsing the text
back (lexer lane), lowering, the byte entry, and a variable number of functions.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile, two functions.** -/
theorem decompile_twoConstI32 (b₁ b₂ : BitVec 32) :
    Convert.decompile (twoConstI32 b₁ b₂) =
      .ok (twoConstAst (Convert.intLit .i32 b₁) (Convert.intLit .i32 b₂)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_twoConstI32 b₁ b₂

/-- **Render, two functions.** -/
theorem render_twoConstI32 (b₁ b₂ : BitVec 32) :
    Render.render (twoConstAst (Convert.intLit .i32 b₁) (Convert.intLit .i32 b₂)) =
      .ok (twoConstText (Literal.intSpelling b₁) (Literal.intSpelling b₂)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_twoConstI32 b₁ b₂

/-- `f_1`, the generated name of function 1. -/
theorem funcName_one : Convert.funcName 1 = "f_1" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.funcName_one

end Silmaril.Wasm.Wax.Full.Decompile.Param
