module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.Thms

@[expose] public section

/-! # Proofs: production `moduleField` reads an untyped global definition -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse

theorem frun_definition_untypedGlobal {ts : Array LToken} {i n s : Nat} {isMut : Bool}
    {x : String} {etoks : List Token} {ce : Nat} {et : Instr Loc} {r : List Token}
    (he : ExprCursor etoks ce et)
    (h : (KL ts).drop i = untypedGlobalToks isMut x etoks ++ r) :
    ∃ lx e sp, frun (definition ts (n + ce + 1) s []) i =
        .ok (⟨.global ⟨x, lx⟩ isMut none e [], sp⟩,
          i + (untypedGlobalToks isMut x etoks).length) ∧
      relocInstr Loc.dummy e = et := by
  have h0 : (KL ts).drop i = mutTok isMut :: .ident x :: .equal :: (etoks ++ .semi :: r) := by
    rw [h]; simp [untypedGlobalToks]
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h0 rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨lx, hx⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨leq, heq⟩ := frun_expect (w := "'='") h2
  have h3 := fdrop_succ h2
  obtain ⟨e, kd, hex, hrel⟩ := he ts (i + 1 + 1 + 1) n r h3
  have h4 := fdrop_add h3
  obtain ⟨lsemi, hsemi⟩ := frun_expect (w := "';'") h4
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts ds (i + 1 + 1 + 1 + etoks.length + 1)
  refine ⟨lx, e, sp, ?_, hrel⟩
  have hlen : i + 1 + 1 + 1 + etoks.length + 1 =
      i + (untypedGlobalToks isMut x etoks).length := by
    simp [untypedGlobalToks]; omega
  rw [← hlen]
  have hmt : (mutTok isMut == Token.let_) = isMut := by cases isMut <;> rfl
  cases isMut <;>
  · simp only [mutTok] at h0 htok hmt ⊢
    simp only [definition, frun_bind, hds, hpk, htok, ha, hx,
      frun_accept_no (u := .colon) h2 (by decide),
      Bool.false_eq_true, ↓reduceIte, frun_pure, heq, hex,
      hsemi, List.isEmpty_nil, hsp, hmt]

theorem fieldCursor_untypedGlobal {isMut : Bool} {x : String} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) :
    FieldCursor (untypedGlobalToks isMut x etoks) (ce + 2) (untypedGlobalTarget isMut x et) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = mutTok isMut :: .ident x :: .equal :: (etoks ++ .semi :: r) := by
    rw [h]; simp [untypedGlobalToks]
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨lx, e, sp, hdef, hrel⟩ :=
    frun_definition_untypedGlobal (n := k) (s := s) (he := he) h
  refine ⟨⟨.global ⟨x, lx⟩ isMut none e [], sp⟩, ?_, ?_⟩
  · have hf : k + (ce + 2) = (k + ce + 1) + 1 := by omega
    rw [hf]
    cases isMut <;>
    · simp only [mutTok] at h0
      simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2,
        frun_attrList_none (n := k + ce) h0 (by simp), hdef, frun_pure]
  · simp [relocLocatedField, relocField, untypedGlobalTarget, relocIdent, hrel]

theorem untypedGlobalSeg_ok {isMut : Bool} {x : String} {etoks : List Token} {ce : Nat}
    {et : Instr Loc} (he : ExprCursor etoks ce et) (hce : ce ≤ 64 * etoks.length) :
    (untypedGlobalSeg isMut x etoks ce et).Ok := by
  refine ⟨⟨mutTok isMut, _, rfl, by cases isMut <;> simp [mutTok], by cases isMut <;> rfl⟩, ?_,
    fieldCursor_untypedGlobal he⟩
  simp [untypedGlobalSeg, untypedGlobalToks]; omega

theorem untypedI32GlobalSeg_ok (isMut : Bool) (x : String) (b : BitVec 32) :
    (untypedI32GlobalSeg isMut x b).Ok :=
  untypedGlobalSeg_ok
    (Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalRoundTrip.exprCursor_i32Lit b) (by
    by_cases hn : b.toInt < 0 <;> simp [signedKinds, litNeg, hn])

theorem untypedI64GlobalSeg_ok (isMut : Bool) (x : String) (b : BitVec 64) :
    (untypedI64GlobalSeg isMut x b).Ok :=
  untypedGlobalSeg_ok
    (Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalI64RoundTrip.exprCursor_i64Lit b)
    (by simp [leafKinds]; omega)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.UntypedGlobalParse
