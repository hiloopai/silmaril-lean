module

public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

/-! # Lex the rendered numeric-constant modules

For every bit pattern `b : BitVec 64` (`i64`):

* `intSpelling_toList`: the decompiler's integer spelling `Literal.intSpelling b` is
  `LexInt.signedChars b` (at every width);
* `lex_constI64Text`: production `lex` of the rendered module
  `constModuleText "i64" ("(" ++ intSpelling b ++ " : i64)")` succeeds, with token kinds
  `constModKinds "i64" (leafKinds .i64 0 b)`;
* `renderLex_constI64`: composed with #8607's `render_constI64`, production render of the
  decompiled `i64` constant module, then production `lex`, gives those kinds.

and, for every bit pattern of the width (`f32`, `f64`):

* `lex_constF32Text`, `renderLex_constF32`: the `f32` module `( ±mag : f32 )` lexes as
  `constModKinds "f32" (f32LitKinds neg mag)`;
* `lex_constF64Text`, `renderLex_constF64`: the `f64` module `±mag` lexes as
  `constModKinds "f64" (floatSignedKinds neg mag)`.

Here `neg` and `mag` are the production `floatNeg` and `floatMag` of the bits. The sign is not
restated: negative zero is `-0x0p+0`, a negative NaN is `-nan:0x…`, and `-inf` is `.minus .inf`.
There are no assumptions on the bits, because production render fixes the spelling. Every run
has four parts:

* the shared module prefix spine (`seg_numPrefix`, for any result-type name);
* the literal segment before `;`;
* the `;` `}` tail;
* `eof`.

This is lexing only: no parser claim and no read-back claim.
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

/-- **Lex** the rendered `f32` constant module, with the production sign and magnitude. -/
theorem lex_constF32Text (b : BitVec 32) :
    ∃ ts, lex (constModuleText "f32"
        ("(" ++ signedText (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++ " : f32)")).toUTF8
      = .ok ts ∧ ts.toList.map (·.tok) =
        constModKinds "f32" (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) :=
  Proofs.Wasm.Wax.Full.LexInt.NumModule.lex_constF32Text b

/-- **Render, then lex** the decompiled `f32` constant module. -/
theorem renderLex_constF32 (b : BitVec 32) :
    ∃ s ts, Render.render (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) = .ok s ∧
      lex s.toUTF8 = .ok ts ∧ ts.toList.map (·.tok) =
        constModKinds "f32" (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) := by
  obtain ⟨ts, h1, h2⟩ := lex_constF32Text b
  exact ⟨_, ts, render_constF32 b, h1, h2⟩

/-- **Lex** the rendered `f64` constant module, with the production sign and magnitude. -/
theorem lex_constF64Text (b : BitVec 64) :
    ∃ ts, lex (constModuleText "f64"
        (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) =
        constModKinds "f64"
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)) :=
  Proofs.Wasm.Wax.Full.LexInt.NumModule.lex_constF64Text b

/-- **Render, then lex** the decompiled `f64` constant module. -/
theorem renderLex_constF64 (b : BitVec 64) :
    ∃ s ts, Render.render (constModuleAst .f64 (Decompile.Convert.floatLit .f64 b)) = .ok s ∧
      lex s.toUTF8 = .ok ts ∧ ts.toList.map (·.tok) =
        constModKinds "f64"
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)) := by
  obtain ⟨ts, h1, h2⟩ := lex_constF64Text b
  exact ⟨_, ts, render_constF64 b, h1, h2⟩

end Silmaril.Wasm.Wax.Full.LexInt
