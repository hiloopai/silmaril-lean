module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: the signed float window before an arbitrary stopping cursor

`TailStops ts j`: at cursor `j`, production `exprTail` returns its left operand unchanged, at
every fuel, level, start and kind. The signed float window `floatSignedKinds neg mag` parses to
`signedFloat neg mag` whenever the cursor right after it satisfies `TailStops`
(`frun_float_signed_tail`). This holds before `;`, `)`, `]`, `}` and `,` (`tailStops_of_stops`),
and is the shape needed before the `:` of an ascription.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatInner

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse (frun_exprTail_stops)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse (frun_operand_float)

/-- Production `exprTail` stops at cursor `j`. -/
def TailStops (ts : Array LToken) (j : Nat) : Prop :=
  ∀ n mp s (lhs : Instr Loc) (k : Kind),
    frun (exprTail ts (n + 1) mp false s lhs k) j = .ok ((lhs, k), j)

theorem tailStops_of_stops {ts : Array LToken} {j : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop j = u :: r) (hu : Stops 0 u) : TailStops ts j :=
  fun _ _ _ _ _ => frun_exprTail_stops h hu

theorem frun_expr_float_tail {ts : Array LToken} {i n mp : Nat} {mag : String} {r : List Token}
    (h : (KL ts).drop i = floatMagTok mag :: r) (ht : TailStops ts (i + 1)) :
    ∃ l, frun (expr ts (n + 2) mp false) i = .ok ((mkI (.float mag) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := frun_operand_float (n := n) h
  refine ⟨l, ?_⟩
  simp only [expr, frun_bind, hs, hop, ht n mp s]

theorem frun_operand_float_neg_tail {ts : Array LToken} {i n : Nat} {mag : String}
    {r : List Token} (h : (KL ts).drop i = .minus :: floatMagTok mag :: r)
    (ht : TailStops ts (i + 2)) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 3)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃, .plain), i + 2) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_float_tail (n := n) (mp := 13) (fdrop_succ h) ht
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 2)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]

/-- **The signed float window**, before any cursor where `exprTail` stops. -/
theorem frun_float_signed_tail {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ r)
    (ht : TailStops ts (i + (floatSignedKinds neg mag).length)) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag := by
  cases neg
  · have h' : (KL ts).drop i = floatMagTok mag :: r := by simpa [floatSignedKinds] using h
    have ht' : TailStops ts (i + 1) := by simpa [floatSignedKinds] using ht
    obtain ⟨l, he⟩ := frun_expr_float_tail (n := n + 2) (mp := 0) h' ht'
    refine ⟨_, by simpa [floatSignedKinds] using he, ?_⟩
    simp [signedFloat, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc, relocHints,
      mkI]
  · have h' : (KL ts).drop i = .minus :: floatMagTok mag :: r := by
      simpa [floatSignedKinds] using h
    have ht' : TailStops ts (i + 2) := by simpa [floatSignedKinds] using ht
    obtain ⟨s, hs⟩ := frun_startPos ts i
    obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_float_neg_tail (n := n) h' ht'
    refine ⟨mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃, ?_, ?_⟩
    · simp only [expr, frun_bind, hs, hop, ht' (n + 2) 0 s]
      simp [floatSignedKinds]
    · simp [signedFloat, Convert.mk, Convert.L, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
        relocLocated, relocHints, mkI, Located.noLoc]

/-- Before a `Stops 0` token the tail-stop holds, recovering `FloatParse.expr_float_signed`. -/
theorem frun_float_signed_stops {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {u : Token} {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ u :: r)
    (hu : Stops 0 u) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag :=
  frun_float_signed_tail h (tailStops_of_stops (fdrop_add h) hu)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatInner
