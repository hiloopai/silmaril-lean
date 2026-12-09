module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: the `i64` constant module reads back

An instance of the constant-module skeleton with the ascribed body `(±n : i64)`, through the
minimum-fuel hook `parseTokens_constBody_from` (`d = 2`): the body parser `expr_i64_lit` needs
`expr` fuel `n + 6`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.I64ModuleParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
open Silmaril.Wasm.Wax.Full.LexInt

/-- The lexer's `i64` leaf kinds are the parser's `i64LitKinds`. -/
theorem leafKinds_i64 (b : BitVec 64) :
    leafKinds .i64 0 b = i64LitKinds (decide (b.toInt < 0)) b := by
  show Token.lparen :: (signedKinds (w := 64) b ++ [.colon, .ident "i64", .rparen]) = _
  unfold signedKinds i64LitKinds litNeg litDigits
  cases decide (b.toInt < 0) <;> rfl

theorem bodyHead_i64 (neg : Bool) (b : BitVec 64) : BodyHead (i64LitKinds neg b) :=
  ⟨_, _, rfl, Or.inr (Or.inl rfl)⟩

theorem bodyExpr_i64 {ts : Array LToken} (b : BitVec 64) (n i : Nat) (r : List Token)
    (hn : 2 ≤ n) (h : (KL ts).drop i = i64LitKinds (decide (b.toInt < 0)) b ++ .semi :: r) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (i64LitKinds (decide (b.toInt < 0)) b).length) ∧
      relocInstr Loc.dummy e = Convert.intLit .i64 b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨e, he, hr⟩ := expr_i64_lit (n := m) h (Or.inl (by simp))
  exact ⟨e, he, hr.trans (intLit_eq_litWax .i64 b).symm⟩

/-- **`i64`, token level**: any token array with the kinds of the `i64` constant module parses
to it, up to locations. -/
theorem parseTokens_constI64 {ts : Array LToken} (b : BitVec 64)
    (h : ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .i64 (Convert.intLit .i64 b) := by
  rw [leafKinds_i64] at h
  exact parseTokens_constBody_from (st := .i64) (d := 2) (bodyHead_i64 _ b)
    (fun n i r hn hd => bodyExpr_i64 b n i r hn hd) (by decide) h

/-- **`i64`, text level**: production render, then production `parseString`. -/
theorem parseString_render_constI64 (b : BitVec 64) :
    ∃ s p, Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .i64 (Convert.intLit .i64 b) := by
  obtain ⟨s, ts, hr, hl, hk⟩ := renderLex_constI64 b
  obtain ⟨p, hp, hrel⟩ := parseTokens_constI64 b hk
  exact ⟨s, p, hr, by simp only [parseString, parseBytes, hl, hp], hrel⟩

/-- **`i64`, source prefix**: decompile, render and parse `i64.const b`. -/
theorem sourcePrefix_constI64 (b : BitVec 64) :
    (RoundTrip.sourcePrefix (constI64 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .i64 (Convert.intLit .i64 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constI64 b
  rw [RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constI64 b) hr hp]
  simp [Except.map, hrel]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.I64ModuleParse
