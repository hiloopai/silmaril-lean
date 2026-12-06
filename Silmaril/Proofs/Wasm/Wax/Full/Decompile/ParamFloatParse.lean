module

public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: parse a signed float literal

* `frun_operand_float`: production `operand` reads the magnitude token `floatMagTok mag` (a
  `.float mag` token, or the keyword `.inf` when `mag = "inf"`) as the leaf `.float mag`;
* `frun_expr_float`: production `expr` reads it as a whole expression before a `Stops 0` token;
* `frun_operand_float_neg`: `.minus` then the magnitude is the unary negation of that leaf;
* `frun_float_signed`: the signed window `floatSignedKinds neg mag`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse (frun_exprTail_stops)

theorem frun_operand_float {ts : Array LToken} {i n : Nat} {mag : String} {r : List Token}
    (h : (KL ts).drop i = floatMagTok mag :: r) :
    ∃ l, frun (operand ts (n + 1)) i = .ok ((mkI (.float mag) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  refine ⟨lt.loc, ?_⟩
  unfold floatMagTok at htok
  split at htok
  · subst_vars
    simp only [operand, frun_bind, hs, hpk, htok, ha, frun_pure]
  · simp only [operand, frun_bind, hs, hpk, htok, ha, frun_pure]

theorem frun_expr_float {ts : Array LToken} {i n mp : Nat} {mag : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = floatMagTok mag :: u :: r) (hu : Stops 0 u) :
    ∃ l, frun (expr ts (n + 2) mp false) i = .ok ((mkI (.float mag) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_float (n := n) h
  refine ⟨l, ?_⟩
  simp only [expr, frun_bind, hs, hop, frun_exprTail_stops (mp := mp) (fdrop_succ h) hu]

theorem frun_operand_float_neg {ts : Array LToken} {i n : Nat} {mag : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = .minus :: floatMagTok mag :: u :: r)
    (hu : Stops 0 u) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 3)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃, .plain), i + 2) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_float (n := n) (mp := 13) (fdrop_succ h) hu
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 2)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]

theorem frun_float_signed {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag := by
  cases neg
  · have h' : (KL ts).drop i = floatMagTok mag :: u :: r := by simpa [floatSignedKinds] using h
    obtain ⟨l, he⟩ := frun_expr_float (n := n + 2) (mp := 0) h' hu
    refine ⟨_, he, ?_⟩
    simp [signedFloat, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc, relocHints,
      mkI]
  · have h' : (KL ts).drop i = .minus :: floatMagTok mag :: u :: r := by
      simpa [floatSignedKinds] using h
    obtain ⟨s, hs⟩ := frun_startPos ts i
    obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_float_neg (n := n) h' hu
    have htail : (KL ts).drop (i + 2) = u :: r := fdrop_succ (fdrop_succ h')
    refine ⟨mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃, ?_, ?_⟩
    · simp only [expr, frun_bind, hs, hop, frun_exprTail_stops htail hu]
      simp [floatSignedKinds]
    · simp [signedFloat, Convert.mk, Convert.L, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
        relocLocated, relocHints, mkI, Located.noLoc]

/-- The decompiled `f64` literal is the signed literal of the production sign and magnitude. -/
theorem floatLit_f64 (b : BitVec 64) :
    Convert.floatLit .f64 b = signedFloat (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) := by
  simp only [Convert.floatLit, signedFloat, floatNeg, floatMag]
  rfl

/-- Lex the rendered `f64` constant module, then parse its body expression. -/
theorem lexExpr_constF64 (b : BitVec 64) (n : Nat) :
    ∃ ts, lex (constModuleText "f64"
        (signedText (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))).toUTF8 = .ok ts ∧
      ∃ e, frun (expr ts (n + 4) 0 false) (numPrefixKinds "f64").length =
        .ok ((e, .plain), (numPrefixKinds "f64").length +
          (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat)).length) ∧
        relocInstr Loc.dummy e = Convert.floatLit .f64 b := by
  obtain ⟨ts, hlex, hk⟩ := lex_constF64Text b
  refine ⟨ts, hlex, ?_⟩
  have hd : (KL ts).drop (numPrefixKinds "f64").length =
      floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) ++
        .semi :: [.rbrace, .eof] := by
    rw [show KL ts = ts.toList.map (·.tok) from rfl, hk, constModKinds, List.append_assoc,
      List.drop_left]
  obtain ⟨e, he, hr⟩ := frun_float_signed (n := n) hd (Or.inl (by simp))
  exact ⟨e, he, hr.trans (floatLit_f64 b).symm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse
