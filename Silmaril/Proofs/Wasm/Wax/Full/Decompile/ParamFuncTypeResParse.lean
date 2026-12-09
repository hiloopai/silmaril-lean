module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: function-type declarations with zero, one or several results -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

abbrev RSt := Option (List ValType) × Array ValType

/-- The loop body of the parenthesized `resultType`. -/
def rtBody (ts : Array LToken) : Nat → RSt → P (ForInStep RSt) :=
  fun _ s => do
    let v ← valType ts
    let c ← accept ts .comma
    if c = true then do
      let d ← accept ts .rparen
      if d = true then pure (ForInStep.done (some (s.2.push v).toList, s.2.push v))
      else pure (ForInStep.yield (none, s.2.push v))
    else do
      let _ ← expect ts .rparen "',' or ')'"
      pure (ForInStep.done (some (s.2.push v).toList, s.2.push v))

/-- The result loop over a non-empty list of numeric types before `)`. -/
theorem rloop {ts : Array LToken} : ∀ (rs : List SType) (acc : Array ValType) (i : Nat)
    (L : List Nat) (r : List Token), rs ≠ [] →
    (KL ts).drop i = tyListToks rs ++ .rparen :: r → rs.length ≤ L.length →
    ∃ acc', frun (forIn L ((none, acc) : RSt) (rtBody ts)) i =
      .ok ((some (acc.toList ++ rs.map SType.full), acc'), i + (tyListToks rs).length + 1)
  | [], _, _, _, _, h, _, _ => absurd rfl h
  | [R], acc, i, a :: L, r, _, h, _ => by
    have h0 : (KL ts).drop i = .ident R.name :: .rparen :: r := by simpa [tyListToks] using h
    have hv := frun_valType h0
    have h1 := fdrop_succ h0
    obtain ⟨_, he⟩ := frun_expect (w := "',' or ')'") h1
    refine ⟨acc.push R.full, ?_⟩
    rw [frun_forIn_cons]
    simp only [rtBody, frun_bind, hv, frun_accept_no (u := .comma) h1 (by simp),
      Bool.false_eq_true, ↓reduceIte, he, frun_pure]
    simp [tyListToks]
  | R :: S :: rest, acc, i, a :: L, r, _, h, hl => by
    have h0 : (KL ts).drop i = .ident R.name :: .comma ::
        (tyListToks (S :: rest) ++ .rparen :: r) := by simpa [tyListToks] using h
    have hv := frun_valType h0
    have h1 := fdrop_succ h0
    have h2 := fdrop_succ h1
    have h2' : (KL ts).drop (i + 1 + 1) = .ident S.name ::
        ((tyListToks (S :: rest)).tail ++ .rparen :: r) := by
      rw [h2]; cases rest <;> simp [tyListToks]
    obtain ⟨acc', hrec⟩ := rloop (S :: rest) (acc.push R.full) (i + 1 + 1) L r (by simp) h2
      (by simp at hl ⊢; omega)
    refine ⟨acc', ?_⟩
    rw [frun_forIn_cons]
    simp only [rtBody, frun_bind, hv, frun_accept_yes h1, ↓reduceIte,
      frun_accept_no (u := .rparen) h2' (by simp), Bool.false_eq_true, frun_pure, hrec]
    simp [tyListToks]; omega

/-- **Parenthesized results** `( R₁ , … , Rₘ )`, `m ≥ 1`, followed by anything. -/
theorem frun_resultType_paren {ts : Array LToken} {i : Nat} {rs : List SType} {r : List Token}
    (hne : rs ≠ []) (h : (KL ts).drop i = .lparen :: (tyListToks rs ++ .rparen :: r)) :
    frun (resultType ts) i = .ok (rs.map SType.full, i + 1 + (tyListToks rs).length + 1) := by
  have h1 := fdrop_succ h
  obtain ⟨_, ha, _⟩ := frun_advance h
  have hsz : rs.length ≤ ts.size + 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons,
      List.length_append] at this
    have := tyListToks_length_le rs
    omega
  obtain ⟨acc', hl⟩ := rloop (ts := ts) rs #[] (i + 1) (List.range' 0 (ts.size + 1)) r hne h1
    (by simp; omega)
  obtain ⟨t0, r0, ht0⟩ : ∃ t0 r0, tyListToks rs ++ .rparen :: r = t0 :: r0 ∧ t0 ≠ .rparen := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons R rest =>
      cases rest with
      | nil => exact ⟨.ident R.name, .rparen :: r, by simp [tyListToks], by simp⟩
      | cons S rest' =>
        exact ⟨.ident R.name, .comma :: (tyListToks (S :: rest') ++ .rparen :: r),
          by simp [tyListToks], by simp⟩
  have h1' : (KL ts).drop (i + 1) = t0 :: r0 := by rw [h1, ht0.1]
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  unfold resultType
  simp only [frun_bind, frun_peek h, beq_self_eq_true, ↓reduceIte, ha,
    frun_accept_no (u := .rparen) h1' ht0.2, Bool.false_eq_true,
    Std.Legacy.Range.forIn_eq_forIn_range', hrs]
  rw [show (rtBody ts) = _ from rfl] at hl
  erw [hl]
  simp [frun_pure]

/-- **`funcType` with zero, one or several results**, followed by `;`. -/
theorem frun_funcType_res {ts : Array LToken} {i : Nat} {ps rs : List SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: (tyListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) :
    ∃ ft, frun (funcType ts) i =
        .ok (ft, i + 1 + (tyListToks ps).length + 1 + (resListToks rs).length) ∧
      ft.params.map pview = ps.map (fun T => (none, T.full)) ∧ ft.results = rs.map SType.full := by
  obtain ⟨lt, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  have hsz : ps.length < ts.size + 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons,
      List.length_append] at this
    have := tyListToks_length_le ps
    omega
  obtain ⟨acc, hloop, hacc⟩ := uparams_loop ps #[] (i + 1) (List.range' 0 (ts.size + 1)) _ h1
    (by simp; omega)
  have h2 : (KL ts).drop (i + 1 + (tyListToks ps).length + 1) = resListToks rs ++ .semi :: r := by
    have := fdrop_add (l := tyListToks ps ++ [.rparen]) (r := resListToks rs ++ .semi :: r)
      (by rw [h1]; simp)
    simpa [Nat.add_assoc] using this
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  rw [funcType_eq]
  match rs, h2 with
  | [], h2 =>
    simp only [resListToks, List.nil_append] at h2
    refine ⟨{ params := acc.toList, results := [] }, ?_, by simpa using hacc, rfl⟩
    simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
      frun_accept_no (u := .arrow) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_pure,
      resListToks, List.length_nil, Nat.add_zero]
  | [R], h2 =>
    simp only [resListToks, List.cons_append, List.nil_append] at h2
    have h3 := fdrop_succ h2
    have hv := frun_valType h3
    refine ⟨{ params := acc.toList, results := [R.full] }, ?_, by simpa using hacc, rfl⟩
    simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
      frun_accept_yes h2, ↓reduceIte, resultType, frun_peek h3,
      show (Token.ident R.name == Token.lparen) = false by simp, Bool.false_eq_true, hv, frun_pure]
    simp [resListToks]
  | R :: S :: rest, h2 =>
    simp only [resListToks, List.cons_append, List.append_assoc] at h2
    have h3 := fdrop_succ h2
    have hres := frun_resultType_paren (rs := R :: S :: rest) (r := .semi :: r) (by simp)
      (by rw [h3]; simp)
    refine ⟨{ params := acc.toList, results := (R :: S :: rest).map SType.full }, ?_,
      by simpa using hacc, rfl⟩
    simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
      frun_accept_yes h2, ↓reduceIte, hres, frun_pure]
    simp [resListToks]; omega

theorem fieldCursor_typeDeclR (tn : String) (ps rs : List SType) :
    FieldCursor (typeDeclRToks tn ps rs) 1 (typeDeclRTarget tn ps rs) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .type_ :: .ident tn :: .equal :: .fn :: (.lparen ::
      (tyListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) := by
    rw [h]; simp [typeDeclRToks]
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  obtain ⟨_, ha0, _⟩ := frun_advance h0
  have h1 := fdrop_succ h0
  obtain ⟨l₀, hi⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨_, he⟩ := frun_expect (w := "'='") h2
  have h3 := fdrop_succ h2
  obtain ⟨_, ha3, _⟩ := frun_advance h3
  have h4 := fdrop_succ h3
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType_res h4
  have h5 : (KL ts).drop (i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 +
      (resListToks rs).length) = .semi :: r := by
    have := fdrop_add (l := .lparen :: (tyListToks ps ++ .rparen :: resListToks rs))
      (r := .semi :: r) (by rw [h4]; simp)
    rw [show i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + (resListToks rs).length =
      i + 1 + 1 + 1 + 1 + (.lparen :: (tyListToks ps ++ .rparen :: resListToks rs)).length
      by simp; omega]
    exact this
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 +
    (resListToks rs).length + 1)
  refine ⟨⟨.type_ [⟨(⟨tn, l₀⟩, ⟨.func ft, none, true, none, none⟩), sp⟩], sp⟩, ?_, ?_⟩
  · have hlen : i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + (resListToks rs).length + 1 =
        i + (typeDeclRToks tn ps rs).length := by simp [typeDeclRToks]; omega
    rw [← hlen]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, ha0, hi,
      frun_accept_no (u := .colon) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_peek2 h2,
      typeDefRest, he, frun_accept_no (u := .open_) h3 (by simp),
      frun_accept_no (u := .describes) h3 (by simp), frun_accept_no (u := .descriptor) h3 (by simp),
      compType, frun_peek h3, ha3, hft, hsemi, hsp, frun_pure]
    rfl
  · obtain ⟨qs, rs'⟩ := ft
    simp only at hp hr
    subst hr
    simp [relocLocatedField, relocField, relocRecType, relocSubType, relocCompType, relocFuncType,
      relocIdent, typeDeclRTarget, funcTypeR, reloc_params qs ps hp, sType_reloc]

theorem typeDeclRSeg_ok (tn : String) (ps rs : List SType) : (typeDeclRSeg tn ps rs).Ok :=
  ⟨⟨.type_, _, rfl, by simp, rfl⟩, by simp [typeDeclRSeg, typeDeclRToks]; omega,
    fieldCursor_typeDeclR tn ps rs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
