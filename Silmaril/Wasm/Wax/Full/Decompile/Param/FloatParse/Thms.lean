module

public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatParse

/-! # Parse a signed float literal, and the `f64` constant module's literal from text

The tokenizer and the term parser are split.

**Term parser** (`expr_float_signed`). Take a token array `ts` whose kinds from cursor `i` are
`floatSignedKinds neg mag ++ u :: r`: an optional `.minus`, then the magnitude token
`floatMagTok mag` (a `.float mag` token, or the keyword `.inf` when `mag = "inf"`). Assume `u`
ends an expression (`Stops 0 u`: `;`, `)`, `]`, `}` or `,`, since no binary operator has level
below 0). Then production `Parse.expr` with fuel `n + 4`, for any `n`, consumes exactly that
window. Modulo locations (`relocInstr Loc.dummy`), it returns the decompiler's signed literal:
the leaf `.float mag`, negated with `.neg` when `neg`. The cursor, the suffix `r` and the
magnitude string are arbitrary.

**Text to term, `f64`** (`lexExpr_constF64`, `renderLexExpr_constF64`). Take any `b : BitVec 64`
and its production sign and magnitude (`floatNeg 11 52`, `floatMag 11 52`). Production `lex`
of the rendered `f64` constant module succeeds; this is `LexInt.lex_constF64Text`, so lexing is
proved, not assumed. Production `Parse.expr`, started at the body literal (the cursor after the
module prefix `numPrefixKinds "f64"`), then returns `Convert.floatLit .f64 b` modulo locations,
and stops at the `;`. The only parameter is the fuel slack `n`. With `render_constF64`,
the text is the production rendering of the decompiled module.

Scope: this is the `f64` case, whose literal is unascribed. The `f32` literal `(±mag : f32)`
goes through the parenthesized ascription path of `operand`, which first stops the inner
expression at `:`. That cursor-tail step is shared with the separate `i64` integer-colon task
and is not claimed here. This is not a whole-module parse, and it makes no lowering claim. The
spelling's bits are `Param.floatBits_decompiled`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.LexInt

/-- **Term parser**: a signed float literal window, at any cursor, before any `Stops 0` token. -/
theorem expr_float_signed {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.frun_float_signed h hu

/-- The decompiled `f64` literal is the signed literal of the production sign and magnitude. -/
theorem floatLit_f64 (b : BitVec 64) :
    Convert.floatLit .f64 b = signedFloat (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.floatLit_f64 b

/-- **Text to term**: lex the `f64` constant module, then parse its literal. -/
theorem lexExpr_constF64 (b : BitVec 64) (n : Nat) :
    ∃ ts, lex (constModuleText "f64"
        (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))).toUTF8 = .ok ts ∧
      ∃ e, frun (expr ts (n + 4) 0 false) (numPrefixKinds "f64").length =
        .ok ((e, .plain), (numPrefixKinds "f64").length +
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)).length) ∧
        relocInstr Loc.dummy e = Convert.floatLit .f64 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.lexExpr_constF64 b n

/-- **Render, lex, parse**: the decompiled `f64` constant module's literal reads back. -/
theorem renderLexExpr_constF64 (b : BitVec 64) (n : Nat) :
    ∃ s ts, Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok s ∧
      lex s.toUTF8 = .ok ts ∧
      ∃ e, frun (expr ts (n + 4) 0 false) (numPrefixKinds "f64").length =
        .ok ((e, .plain), (numPrefixKinds "f64").length +
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)).length) ∧
        relocInstr Loc.dummy e = Convert.floatLit .f64 b := by
  obtain ⟨ts, h1, h2⟩ := lexExpr_constF64 b n
  exact ⟨_, ts, render_constF64 b, h1, h2⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
