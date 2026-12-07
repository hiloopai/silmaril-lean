module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeResParse
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: function-type declarations with named or unnamed numeric parameters -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse

/-- What a parsed parameter must view as. -/
def pview' (p : PItem) : Option String × ValType := (p.1, p.2.full)

/-- One parameter, before `,` or `)`. -/
theorem frun_funcParam_item {ts : Array LToken} {i : Nat} {p : PItem} {u : Token}
    {r : List Token} (h : (KL ts).drop i = pItemToks p ++ u :: r) (hu : u ≠ .colon) :
    ∃ lp, frun (funcParam ts) i = .ok (lp, i + (pItemToks p).length) ∧ pview lp = pview' p := by
  obtain ⟨x, T⟩ := p
  cases x with
  | none =>
    obtain ⟨sp, hf⟩ := frun_funcParam_unnamed (T := T) (u := u) (r := r) (by simpa [pItemToks] using h) hu
    exact ⟨_, by simpa [pItemToks] using hf, rfl⟩
  | some x =>
    obtain ⟨lp, hf, hv⟩ := frun_funcParam (p := ⟨x, T⟩) (r := u :: r)
      (by simpa [pItemToks, SParam.toks] using h)
    exact ⟨lp, by simpa [pItemToks] using hf, by simpa [SParam.view, pview'] using hv⟩

theorem pListToks_length_le : ∀ ps : List PItem, ps.length ≤ (pListToks ps).length
  | [] => by simp [pListToks]
  | [p] => by obtain ⟨x, T⟩ := p; cases x <;> simp [pListToks, pItemToks]
  | p :: q :: rest => by
    have := pListToks_length_le (q :: rest)
    obtain ⟨x, T⟩ := p
    cases x <;> simp only [pListToks, pItemToks, List.length_cons, List.length_append] at this ⊢ <;>
      omega

theorem pItemToks_ne (p : PItem) : ∃ t rest, pItemToks p = t :: rest ∧ t ≠ .rparen := by
  obtain ⟨x, T⟩ := p
  cases x <;> exact ⟨_, _, rfl, by simp⟩

/-- The parameter loop of `funcType`, over named or unnamed parameters. -/
theorem pparams_loop {ts : Array LToken} : ∀ (ps : List PItem) (acc : PArr) (i : Nat)
    (L : List Nat) (r : List Token), (KL ts).drop i = pListToks ps ++ .rparen :: r →
    ps.length < L.length →
    ∃ acc', frun (forIn L acc (ftBody ts)) i = .ok (acc', i + (pListToks ps).length + 1) ∧
      acc'.toList.map pview = acc.toList.map pview ++ ps.map pview'
  | [], acc, i, a :: L, r, h, _ => by
    refine ⟨acc, ?_, by simp⟩
    simp only [pListToks, List.nil_append] at h
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_yes h, ↓reduceIte, frun_pure, pListToks,
      List.length_nil]
  | [p], acc, i, a :: L, r, h, _ => by
    have h0 : (KL ts).drop i = pItemToks p ++ .rparen :: r := by simpa [pListToks] using h
    obtain ⟨t0, rest0, ht0, hne⟩ := pItemToks_ne p
    have h0' : (KL ts).drop i = t0 :: (rest0 ++ .rparen :: r) := by rw [h0, ht0]; rfl
    obtain ⟨lp, hfp, hv⟩ := frun_funcParam_item h0 (by simp)
    have h1 := fdrop_add h0
    obtain ⟨lt, he⟩ := frun_expect (w := "',' or ')'") h1
    refine ⟨acc.push lp, ?_, by simp [hv]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) h0' hne, Bool.false_eq_true,
      ↓reduceIte, hfp, frun_accept_no (u := .comma) h1 (by simp), Bool.not_false, he, frun_pure]
    simp [pListToks]
  | p :: q :: rest, acc, i, a :: L, r, h, hl => by
    have h0 : (KL ts).drop i = pItemToks p ++ .comma :: (pListToks (q :: rest) ++ .rparen :: r) := by
      simpa [pListToks] using h
    obtain ⟨t0, rest0, ht0, hne⟩ := pItemToks_ne p
    have h0' : (KL ts).drop i = t0 :: (rest0 ++ .comma :: (pListToks (q :: rest) ++ .rparen :: r)) := by
      rw [h0, ht0]; rfl
    obtain ⟨lp, hfp, hv⟩ := frun_funcParam_item h0 (by simp)
    have h1 := fdrop_add h0
    obtain ⟨acc', hrec, hacc⟩ := pparams_loop (q :: rest) (acc.push lp)
      (i + (pItemToks p).length + 1) L r (fdrop_succ h1) (by simp at hl ⊢; omega)
    refine ⟨acc', ?_, by rw [hacc]; simp [hv]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) h0' hne, Bool.false_eq_true,
      ↓reduceIte, hfp, frun_accept_yes h1, Bool.not_true, frun_pure, hrec]
    simp [pListToks]; omega

theorem reloc_pparams : ∀ (qs : List (Located (Option Ident × ValType))) (ps : List PItem),
    qs.map pview = ps.map pview' →
    qs.map (fun p => (⟨(p.desc.1.map (relocIdent Loc.dummy), relocValType Loc.dummy p.desc.2),
      Loc.dummy⟩ : Located (Option Ident × ValType))) = ps.map pItemLoc
  | [], [], _ => rfl
  | q :: qs, p :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    obtain ⟨hq, hr⟩ := h
    refine ⟨?_, reloc_pparams qs ps hr⟩
    obtain ⟨⟨x, t⟩, l⟩ := q
    obtain ⟨y, T⟩ := p
    simp only [pview, pview', Prod.mk.injEq] at hq
    obtain ⟨hx, rfl⟩ := hq
    cases x <;> cases y <;> simp_all [pItemLoc, relocIdent, sType_reloc]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **`funcType` with zero, one or several results**, followed by `;`. -/
theorem frun_funcType_p {ts : Array LToken} {i : Nat} {ps : List PItem} {rs : List SType} {r : List Token}
    (h : (KL ts).drop i = .lparen :: (pListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) :
    ∃ ft, frun (funcType ts) i =
        .ok (ft, i + 1 + (pListToks ps).length + 1 + (resListToks rs).length) ∧
      ft.params.map pview = ps.map pview' ∧ ft.results = rs.map SType.full := by
  obtain ⟨lt, he⟩ := frun_expect (w := "'('") h
  have h1 := fdrop_succ h
  have hsz : ps.length < ts.size + 1 := by
    have := congrArg List.length h
    simp only [List.length_drop, KL, List.length_map, Array.length_toList, List.length_cons,
      List.length_append] at this
    have := pListToks_length_le ps
    omega
  obtain ⟨acc, hloop, hacc⟩ := pparams_loop ps #[] (i + 1) (List.range' 0 (ts.size + 1)) _ h1
    (by simp; omega)
  have h2 : (KL ts).drop (i + 1 + (pListToks ps).length + 1) = resListToks rs ++ .semi :: r := by
    have := fdrop_add (l := pListToks ps ++ [.rparen]) (r := resListToks rs ++ .semi :: r)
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

theorem fieldCursor_typeDeclP (tn : String) (ps : List PItem) (rs : List SType) :
    FieldCursor (typeDeclPToks tn ps rs) 1 (typeDeclPTarget tn ps rs) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .type_ :: .ident tn :: .equal :: .fn :: (.lparen ::
      (pListToks ps ++ .rparen :: (resListToks rs ++ .semi :: r))) := by
    rw [h]; simp [typeDeclPToks]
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
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType_p h4
  have h5 : (KL ts).drop (i + 1 + 1 + 1 + 1 + 1 + (pListToks ps).length + 1 +
      (resListToks rs).length) = .semi :: r := by
    have := fdrop_add (l := .lparen :: (pListToks ps ++ .rparen :: resListToks rs))
      (r := .semi :: r) (by rw [h4]; simp)
    rw [show i + 1 + 1 + 1 + 1 + 1 + (pListToks ps).length + 1 + (resListToks rs).length =
      i + 1 + 1 + 1 + 1 + (.lparen :: (pListToks ps ++ .rparen :: resListToks rs)).length
      by simp; omega]
    exact this
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + (pListToks ps).length + 1 +
    (resListToks rs).length + 1)
  refine ⟨⟨.type_ [⟨(⟨tn, l₀⟩, ⟨.func ft, none, true, none, none⟩), sp⟩], sp⟩, ?_, ?_⟩
  · have hlen : i + 1 + 1 + 1 + 1 + 1 + (pListToks ps).length + 1 + (resListToks rs).length + 1 =
        i + (typeDeclPToks tn ps rs).length := by simp [typeDeclPToks]; omega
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
      relocIdent, typeDeclPTarget, funcTypeP, reloc_pparams qs ps hp, sType_reloc]

theorem typeDeclPSeg_ok (tn : String) (ps : List PItem) (rs : List SType) : (typeDeclPSeg tn ps rs).Ok :=
  ⟨⟨.type_, _, rfl, by simp, rfl⟩, by simp [typeDeclPSeg, typeDeclPToks]; omega,
    fieldCursor_typeDeclP tn ps rs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
