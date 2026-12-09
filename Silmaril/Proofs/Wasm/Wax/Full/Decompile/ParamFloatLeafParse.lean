module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Parse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatInner.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLeafParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatParse

@[expose] public section

/-! # Proofs: float leaves at every precedence level

* `frun_expr_float_at`: a float magnitude token, then an `exprTail` stop at level `mp`.
* `frun_operand_float_neg_at`: `- mag` before any `Stops 13` token. Inside a tree, that is an
  operator of the enclosing expression.
* `frun_operand_fleafKinds`: production `operand` reads `fleafKinds t p b` as `floatWax t b`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

theorem frun_expr_float_at {ts : Array LToken} {i n mp : Nat} {mag : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = floatMagTok mag :: u :: r) (hu : Stops mp u) :
    ∃ l, frun (expr ts (n + 2) mp false) i = .ok ((mkI (.float mag) l, .plain), i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨l, hop⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.frun_operand_float (n := n) h
  exact ⟨l, by simp only [expr, frun_bind, hs, hop,
    CTreeLeafParse.exprTail_stops_at (fdrop_succ h) hu]⟩

theorem frun_operand_float_neg_at {ts : Array LToken} {i n : Nat} {mag : String} {u : Token}
    {r : List Token} (h : (KL ts).drop i = .minus :: floatMagTok mag :: u :: r)
    (hu : Stops 13 u) :
    ∃ l₁ l₂ l₃, frun (operand ts (n + 3)) i =
      .ok ((mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃, .plain), i + 2) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l, he⟩ := frun_expr_float_at (n := n) (mp := 13) (fdrop_succ h) hu
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 2)
  refine ⟨lt.loc, l, sp, ?_⟩
  simp only [operand, frun_bind, hs, hpk, htok, ha, he, hsp, frun_pure]

theorem reloc_signedFloat_true (mag : String) (l₁ l₂ l₃ : Loc) :
    relocInstr Loc.dummy (mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float mag) l₂)) l₃) =
      signedFloat true mag := by
  simp [signedFloat, Convert.mk, Convert.L, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc,
    relocLocated, relocHints, mkI, Located.noLoc]

theorem reloc_signedFloat_false (mag : String) (l : Loc) :
    relocInstr Loc.dummy (mkI (.float mag) l) = signedFloat false mag := by
  simp [signedFloat, Convert.mk, Instr.noLoc, Instr.ofDesc, relocInstr, relocDesc, relocHints,
    mkI]

theorem floatWax_f64 (b : BitVec Silmaril.Wasm.FloatType.f64.width) :
    floatWax .f64 b = signedFloat (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) :=
  (floatLit_eq_floatWax .f64 b).symm.trans (floatLit_f64 b)

/-- **A float leaf at every level.** -/
theorem frun_operand_fleafKinds (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width)
    {ts : Array LToken} {i n : Nat} {u : Token} {r : List Token}
    (h : (KL ts).drop i = fleafKinds t p b ++ u :: r)
    (hu : fleafParen t p b = false → Stops 13 u) :
    ∃ x, frun (operand ts (n + 6)) i = .ok ((x, .plain), i + (fleafKinds t p b).length) ∧
      relocInstr Loc.dummy x = floatWax t b := by
  cases t with
  | f32 =>
    have h' : (KL ts).drop i = f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat) ++
        u :: r := h
    obtain ⟨hin, hcol⟩ := drop_inner h'
    obtain ⟨e, he, hrel⟩ := expr_float_signed_colon (n := n + 1) hin
      (fun _ _ _ _ _ => Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_exprTail_colon hcol)
    obtain ⟨l, hop⟩ := CTreeParse.operand_ascribed (t := .f32)
      (h₀ := by rw [h', f32LitKinds_eq]; rfl) he hcol
    refine ⟨mkI (.cast e (.ascribed SType.f32.full)) l, ?_, ?_⟩
    · rw [hop]
      show _ = Except.ok (_, i + (f32LitKinds _ _).length)
      rw [f32LitKinds_eq]
      simp only [List.length_cons, List.length_append, List.length_nil]
      congr 2; omega
    · rw [reloc_f32 b l hrel, floatLit_eq_floatWax]
  | f64 =>
    cases hp : fleafParen .f64 p b with
    | true =>
      have hneg : floatNeg 11 52 b.toNat = true := by
        simp only [fleafParen, Bool.and_eq_true] at hp; exact hp.1
      have hk : fleafKinds .f64 p b =
          .lparen :: (floatSignedKinds true (floatMag 11 52 b.toNat) ++ [.rparen]) := by
        simp only [fleafKinds, hp, ↓reduceIte]
      rw [hk] at h ⊢
      have h1 : (KL ts).drop (i + 1) =
          floatSignedKinds true (floatMag 11 52 b.toNat) ++ .rparen :: u :: r := by
        rw [fdrop_succ h]; simp
      obtain ⟨e, he, hrel⟩ := expr_float_signed (n := n + 1) h1 (Or.inl (by simp))
      have hj := fdrop_add h1
      refine ⟨e, ?_, ?_⟩
      · rw [CTreeLeafParse.operand_paren_any (n := n + 5) (by rw [h]; rfl) he hj]
        simp; omega
      · rw [hrel, floatWax_f64, hneg]
    | false =>
      have hk : fleafKinds .f64 p b =
          floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat) := by
        simp only [fleafKinds, hp, Bool.false_eq_true, ↓reduceIte]
      rw [hk] at h ⊢
      have hs := hu hp
      cases hneg : floatNeg 11 52 b.toNat with
      | true =>
        rw [hneg] at h
        obtain ⟨l₁, l₂, l₃, hop⟩ := frun_operand_float_neg_at (n := n + 3)
          (by simpa [floatSignedKinds] using h) hs
        refine ⟨mkI (.unOp ⟨.neg, l₁⟩ (mkI (.float (floatMag 11 52 b.toNat)) l₂)) l₃, ?_, ?_⟩
        · rw [hop]; simp [floatSignedKinds]
        · rw [reloc_signedFloat_true, floatWax_f64, hneg]
      | false =>
        rw [hneg] at h
        obtain ⟨l, hop⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.FloatParse.frun_operand_float
          (n := n + 5) (by simpa [floatSignedKinds] using h)
        refine ⟨mkI (.float (floatMag 11 52 b.toNat)) l, ?_, ?_⟩
        · rw [hop]; simp [floatSignedKinds]
        · rw [reloc_signedFloat_false, floatWax_f64, hneg]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatLeafParse
