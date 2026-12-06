module

public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

/-! # Lex the rendered `i64` constant module

For every bit pattern `b : BitVec 64`:

* `intSpelling_toList`: the decompiler's integer spelling `Literal.intSpelling b` is
  `LexInt.signedChars b` (at every width);
* `lex_constI64Text`: production `lex` of the rendered module
  `constModuleText "i64" ("(" ++ intSpelling b ++ " : i64)")` succeeds, with token kinds
  `constModKinds "i64" (leafKinds .i64 0 b)`;
* `renderLex_constI64`: composed with #8607's `render_constI64`, production render of the
  decompiled `i64` constant module, then production `lex`, gives those kinds.

There are no assumptions on `b`, because production render fixes the spelling: the decimal digits
of `|b.toInt|`, a `-` exactly when `b.toInt < 0`, and the `( … : i64)` ascription. The run is the
module prefix (40 steps), the literal leaf (`seg_leaf`, before `;`), the `;` `}` tail and `eof`.
The `f32` and `f64` constants are not covered. This is lexing only: no parser claim and no
read-back claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The decompiler's integer spelling is the sign and digits. -/
theorem intSpelling_toList {N : Nat} (b : BitVec N) :
    (Decompile.Literal.intSpelling b).toList = signedChars b :=
  Proofs.Wasm.Wax.Full.LexInt.NumModule.intSpelling_toList b

/-- **Lex** the rendered `i64` constant module. -/
theorem lex_constI64Text (b : BitVec 64) :
    ∃ ts, lex (constModuleText "i64" ("(" ++ Decompile.Literal.intSpelling b ++ " : i64)")).toUTF8
      = .ok ts ∧ ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b) :=
  Proofs.Wasm.Wax.Full.LexInt.NumModule.lex_constI64Text b

/-- **Render, then lex** the decompiled `i64` constant module. -/
theorem renderLex_constI64 (b : BitVec 64) :
    ∃ s ts, Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) = .ok s ∧
      lex s.toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b) := by
  obtain ⟨ts, h1, h2⟩ := lex_constI64Text b
  exact ⟨_, ts, render_constI64 b, h1, h2⟩

end Silmaril.Wasm.Wax.Full.LexInt
