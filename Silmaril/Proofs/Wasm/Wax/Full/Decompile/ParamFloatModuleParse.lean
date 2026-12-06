module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstModuleParse

@[expose] public section

/-! # Proofs: the numeric-constant module with a float body

An instance of the constant-module skeleton (`ConstModuleParse`) with the signed float body
window `floatSignedKinds neg mag`:

* `bodyHead_float`: its first token is `-`, `FLOAT` or `inf`;
* `bodyExpr_float`: the parser hypothesis, from `FloatParse`'s `expr_float_signed` (`;` ends an
  expression);
* `parseTokens_constF64`, `parseString_render_constF64`, `sourcePrefix_constF64`: the `f64`
  module, with the proved lexer (`renderLex_constF64`) and decompiler (`decompile_constF64`).
  These have no hypotheses.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstModuleParse

theorem bodyHead_float (neg : Bool) (mag : String) : BodyHead (floatSignedKinds neg mag) := by
  unfold BodyHead PlainHead floatSignedKinds floatMagTok
  cases neg
  · by_cases hm : mag = "inf" <;> simp [hm]
  · simp

theorem bodyExpr_float {ts : Array LToken} {neg : Bool} {mag : String} :
    BodyExpr ts (floatSignedKinds neg mag) (signedFloat neg mag) :=
  fun n _ _ h => expr_float_signed (n := n) h (Or.inl (by simp))

/-- **`f64`, token level**: any token array with the kinds of the `f64` constant module parses
to it, up to locations. -/
theorem parseTokens_constF64 {ts : Array LToken} (b : BitVec 64)
    (h : ts.toList.map (·.tok) = constModKinds "f64"
      (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f64 (Convert.floatLit .f64 b) := by
  rw [floatLit_f64]
  exact parseTokens_constBody (st := .f64) (bodyHead_float _ _) bodyExpr_float h

/-- **`f64`, text level**: production render, then production `parseString`. -/
theorem parseString_render_constF64 (b : BitVec 64) :
    ∃ s p, Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f64 (Convert.floatLit .f64 b) := by
  obtain ⟨s, ts, hr, hl, hk⟩ := renderLex_constF64 b
  obtain ⟨p, hp, hrel⟩ := parseTokens_constF64 b hk
  exact ⟨s, p, hr, by simp only [parseString, parseBytes, hl, hp], hrel⟩

/-- **`f64`, source prefix**: decompile, render and parse `f64.const b`. -/
theorem sourcePrefix_constF64 (b : BitVec 64) :
    (RoundTrip.sourcePrefix (constF64 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .f64 (Convert.floatLit .f64 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF64 b
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constF64 b) hr hp]
  simp [Except.map, hrel]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatModuleParse
