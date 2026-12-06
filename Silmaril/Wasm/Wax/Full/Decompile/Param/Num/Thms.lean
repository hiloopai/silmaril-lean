module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNum

@[expose] public section

/-! # The production decompiler and renderer on exported numeric constants

For **every** bit pattern of each scalar type, the following are proved.

* **Decompile.** The production `Convert.decompile` of `constI64 b`, `constF32 b` and `constF64 b`
  returns `constModuleAst` over the production literal helper (`Convert.intLit` or
  `Convert.floatLit`). The proof is kernel evaluation through validation, expression recovery,
  the export check and module assembly.
* **Render.** The production `Render.render` of that AST is `constModuleText`, with a fixed
  template and the literal's text:
  - `i64`: `(n : i64)` or `(-n : i64)`, with the digits `Literal.intSpelling b`;
  - `f32`: the same shape with `: f32`, over an optional `-` and the exact hexadecimal, `inf` or
    `nan:0x…` magnitude (`floatMag`);
  - `f64`: the same signed magnitude, without an ascription (`f64` is the default float type).

  The proof splits on the sign and normalizes through character lists. Its one textual fact is
  that a magnitude never starts with `-`, `+` or `!`, so the renderer writes `-` without
  parentheses.

**Not covered here:**
* parsing the rendered text back. It needs lexer lemmas for these templates, in the lexer lane;
  the `i32` template's are `LexInt.lex_constText`;
* lowering and recompilation;
* the byte entry (`decompileBytes`).

The equalities are on the AST and on rendered text. Locations are `Loc.dummy` throughout, and no
names other than the generated `t_0`/`f_0` occur.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The existing `i32` profile is the `i32` member of this family. -/
theorem constI32_eq (b : BitVec 32) :
    constI32 b = constModule (.num (.int .i32)) (.intConst .i32 b) := rfl

theorem constAst_eq_constModuleAst (b : BitVec 32) :
    constAst b = constModuleAst .i32 (Convert.intLit .i32 b) := rfl

/-- **Decompile, `i64`.** -/
theorem decompile_constI64 (b : BitVec 64) :
    Convert.decompile (constI64 b) = .ok (constModuleAst .i64 (Convert.intLit .i64 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_constI64 b

/-- **Decompile, `f32`.** -/
theorem decompile_constF32 (b : BitVec 32) :
    Convert.decompile (constF32 b) = .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_constF32 b

/-- **Decompile, `f64`.** -/
theorem decompile_constF64 (b : BitVec 64) :
    Convert.decompile (constF64 b) = .ok (constModuleAst .f64 (Convert.floatLit .f64 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_constF64 b

/-- **Render, `i64`.** -/
theorem render_constI64 (b : BitVec 64) :
    Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) =
      .ok (constModuleText "i64" ("(" ++ Literal.intSpelling b ++ " : i64)")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_constI64 b

/-- **Render, `f32`.** -/
theorem render_constF32 (b : BitVec 32) :
    Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) =
      .ok (constModuleText "f32"
        ("(" ++ signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ " : f32)")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_constF32 b

/-- **Render, `f64`.** -/
theorem render_constF64 (b : BitVec 64) :
    Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) =
      .ok (constModuleText "f64" (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_constF64 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
