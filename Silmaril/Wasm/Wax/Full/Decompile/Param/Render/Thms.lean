module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamRender

@[expose] public section

/-! # The production renderer on the parametric constant profile

`render_constAst` holds for **every** `b : BitVec 32`: the production `Render.render` of `constAst b`
returns `constText b`. With `Param.decompile_constI32`, this gives the source text of
decompile → render for every literal.

The proof unfolds the renderer by kernel evaluation and splits on the sign of `b`. It then
normalizes the resulting string through its character list. One lemma is needed about the
digits: `toString n` never starts with `-`, `+` or `!`, so the renderer writes `-n` without
parentheses (`not_prefix_toDigits`).

This is a render equation only. Whether `parseString (constText b)` gives back `constAst b` up to
locations is the parser stage, which needs a lexer lemma for decimal `INT` tokens (coordinated
with task 30dccb84). Lowering is a separate stage (#8417). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The export name's string literal. -/
theorem stringLit_run : Render.stringLit "run".toByteArray.toList = "\"run\"" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.stringLit_run

/-- The digits of `toString n` start with no `-`, `+` or `!` (or any non-digit). -/
theorem not_prefix_toDigits {c : Char} (hc : c.isDigit = false) (n : Nat) :
    ¬ [c] <+: Nat.toDigits 10 n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.not_prefix_toDigits hc n

theorem render_astPos (n : Nat) : Render.render (astPos n) =
    .ok ("type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    " ++
      toString n ++ ";\n}\n") :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_astPos n

theorem render_astNeg (n : Nat) : Render.render (astNeg n) =
    .ok ("type t_0 = fn() -> i32;\n#[export = \"run\"]\nfn f_0: t_0() -> i32 {\n    -" ++
      toString n ++ ";\n}\n") :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_astNeg n

/-- `constAst b` is `astNeg` or `astPos`, by the sign of `b`. -/
theorem constAst_eq (b : BitVec 32) :
    constAst b = if b.toInt < 0 then astNeg (-b.toInt).toNat else astPos b.toInt.toNat :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constAst_eq b

/-- The rendered literal is the spelling whose readback `Decompile.Literal` proves. -/
theorem litText_eq_intSpelling (b : BitVec 32) : litText b = Literal.intSpelling b := rfl

/-- **Parametric render equation.** -/
theorem render_constAst (b : BitVec 32) : Render.render (constAst b) = .ok (constText b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.render_constAst b

/-- **Decompile then render, for every literal.** -/
theorem decompile_render_constI32 (b : BitVec 32) :
    (Convert.decompile (constI32 b) >>= fun a =>
      (Render.render a).mapError Convert.DecompileError.outOfDomain) = .ok (constText b) := by
  rw [decompile_constI32]
  exact congrArg (Except.mapError _) (render_constAst b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
