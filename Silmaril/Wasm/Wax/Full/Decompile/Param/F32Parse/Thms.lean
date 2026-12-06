module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Parse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Parse

/-! # The `f32` literal: tokens, AST, and the reduction of its module read-back

Fix `b : BitVec 32` with production sign `neg = floatNeg 8 23 b` and magnitude
`mag = floatMag 8 23 b`.

**AST.**

* `floatLit_f32`: the decompiled literal `Convert.floatLit .f32 b` is the ascription
  `.cast (signedFloat neg mag) (.ascribed .f32)`, with no locations.
* `reloc_f32`: suppose an expression `e` relocates to `signedFloat neg mag`. Then the parser's
  ascription node `mkI (.cast e (.ascribed f32)) l`, at any location `l`, relocates to
  `Convert.floatLit .f32 b`.

**Tokens.**

* `f32LitKinds_eq`: the literal's token window is `(`, the signed float `floatSignedKinds neg mag`,
  then `:`, `f32` and `)`.
* `bodyHead_f32`: its head `(` fits the constant-module body hook.
* `drop_inner`: at a cursor `i` where the window starts, the signed float starts at `i + 1`, and
  `: f32 )` follows it.

**Reduction** (conditional on `Task.exprF32Lit b`, the open ascribed-literal parser step):

* `parseTokens_constF32_of`: the `f32` constant module's tokens parse back.
* `parseString_render_constF32_of`: production render and `parseString` read the module back.
* `sourcePrefix_constF32_of`: so does `RoundTrip.sourcePrefix (constF32 b)`.

All up to locations. The reduction uses the proved lexer (`renderLex_constF32`), decompiler
(`decompile_constF32`) and module skeleton (`parseTokens_constBody`). The only open step is
`Task.exprF32Lit`, which needs the shared colon-stop and outer ascription cursor lemmas; they
are not attempted here. No elaboration claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The decompiled `f32` literal is the `f32` ascription of the signed literal. -/
theorem floatLit_f32 (b : BitVec 32) :
    Convert.floatLit .f32 b = Convert.mk (.cast
      (signedFloat (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) (.ascribed .f32)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.floatLit_f32 b

/-- A parsed `f32` ascription of the signed literal relocates to the decompiled `f32` literal. -/
theorem reloc_f32 (b : BitVec 32) {e : Instr Loc} (l : Loc)
    (h : relocInstr Loc.dummy e = signedFloat (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat)) :
    relocInstr Loc.dummy (mkI (.cast e (.ascribed SType.f32.full)) l) =
      Convert.floatLit .f32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.reloc_f32 b l h

/-- The `f32` literal window. -/
theorem f32LitKinds_eq (neg : Bool) (mag : String) :
    f32LitKinds neg mag =
      .lparen :: (floatSignedKinds neg mag ++ [.colon, .ident SType.f32.name, .rparen]) := rfl

/-- The `f32` literal window fits the constant-module body hook. -/
theorem bodyHead_f32 (neg : Bool) (mag : String) : BodyHead (f32LitKinds neg mag) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.bodyHead_f32 neg mag

/-- Inside the window: the signed float after `(`, then `: f32 )`. -/
theorem drop_inner {ts : Array LToken} {i : Nat} {neg : Bool} {mag : String} {r : List Token}
    (h : (KL ts).drop i = f32LitKinds neg mag ++ r) :
    (KL ts).drop (i + 1) =
        floatSignedKinds neg mag ++ .colon :: .ident SType.f32.name :: .rparen :: r ∧
      (KL ts).drop (i + 1 + (floatSignedKinds neg mag).length) =
        .colon :: .ident SType.f32.name :: .rparen :: r :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.drop_inner h

/-- **Token level**, given the open `f32` literal step. -/
theorem parseTokens_constF32_of {ts : Array LToken} (b : BitVec 32) (hT : Task.exprF32Lit b)
    (h : ts.toList.map (·.tok) = constModKinds "f32"
      (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat))) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.parseTokens_constF32_of b hT h

/-- **Text level**, given the open `f32` literal step. -/
theorem parseString_render_constF32_of (b : BitVec 32) (hT : Task.exprF32Lit b) :
    ∃ s p, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.parseString_render_constF32_of b hT

/-- **Source prefix**, given the open `f32` literal step. -/
theorem sourcePrefix_constF32_of (b : BitVec 32) (hT : Task.exprF32Lit b) :
    (RoundTrip.sourcePrefix (constF32 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Parse.sourcePrefix_constF32_of b hT

end Silmaril.Wasm.Wax.Full.Decompile.Param
