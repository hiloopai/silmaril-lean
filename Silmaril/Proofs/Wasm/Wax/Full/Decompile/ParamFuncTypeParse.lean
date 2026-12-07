module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Defs
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: named function-type declarations -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse

/-- An unnamed parameter `T`, followed by anything but `:`. -/
theorem frun_funcParam_unnamed {ts : Array LToken} {i : Nat} {T : SType} {u : Token}
    {r : List Token} (h : (KL ts).drop i = .ident T.name :: u :: r) (hu : u ≠ .colon) :
    ∃ sp, frun (funcParam ts) i = .ok (⟨(none, T.full), sp⟩, i + 1) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  have hv := frun_valType h
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1)
  refine ⟨sp, ?_⟩
  cases u <;> simp at hu <;>
  · simp only [funcParam, frun_bind, hs, frun_peek h, frun_peek2 h, hv, hsp, frun_pure]

theorem tyListToks_length_le : ∀ ps : List SType, ps.length ≤ (tyListToks ps).length
  | [] => by simp [tyListToks]
  | [_] => by simp [tyListToks]
  | _ :: U :: rest => by
    have := tyListToks_length_le (U :: rest)
    simp only [tyListToks, List.length_cons] at this ⊢; omega

/-- The parameter loop of `funcType`, over unnamed parameters. -/
theorem uparams_loop {ts : Array LToken} : ∀ (ps : List SType) (acc : PArr) (i : Nat)
    (L : List Nat) (r : List Token), (KL ts).drop i = tyListToks ps ++ .rparen :: r →
    ps.length < L.length →
    ∃ acc', frun (forIn L acc (ftBody ts)) i = .ok (acc', i + (tyListToks ps).length + 1) ∧
      acc'.toList.map pview = acc.toList.map pview ++ ps.map fun T => (none, T.full)
  | [], acc, i, a :: L, r, h, _ => by
    refine ⟨acc, ?_, by simp⟩
    simp only [tyListToks, List.nil_append] at h
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_yes h, ↓reduceIte, frun_pure, tyListToks,
      List.length_nil]
  | [T], acc, i, a :: L, r, h, _ => by
    have h0 : (KL ts).drop i = .ident T.name :: .rparen :: r := by simpa [tyListToks] using h
    obtain ⟨sp, hfp⟩ := frun_funcParam_unnamed h0 (by simp)
    have h1 := fdrop_succ h0
    obtain ⟨lt, he⟩ := frun_expect (w := "',' or ')'") h1
    refine ⟨acc.push ⟨(none, T.full), sp⟩, ?_, by simp [pview]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) h0 (by simp), Bool.false_eq_true,
      ↓reduceIte, hfp, frun_accept_no (u := .comma) h1 (by simp), Bool.not_false, he, frun_pure]
    simp [tyListToks]
  | T :: U :: rest, acc, i, a :: L, r, h, hl => by
    have h0 : (KL ts).drop i = .ident T.name :: .comma ::
        (tyListToks (U :: rest) ++ .rparen :: r) := by simpa [tyListToks] using h
    obtain ⟨sp, hfp⟩ := frun_funcParam_unnamed h0 (by simp)
    have h1 := fdrop_succ h0
    obtain ⟨acc', hrec, hacc⟩ := uparams_loop (U :: rest) (acc.push ⟨(none, T.full), sp⟩)
      (i + 1 + 1) L r (fdrop_succ h1) (by simp at hl ⊢; omega)
    refine ⟨acc', ?_, by rw [hacc]; simp [pview]⟩
    rw [frun_forIn_cons]
    simp only [ftBody, frun_bind, frun_accept_no (u := .rparen) h0 (by simp), Bool.false_eq_true,
      ↓reduceIte, hfp, frun_accept_yes h1, Bool.not_true, frun_pure, hrec]
    simp [tyListToks]; omega

/-- **`funcType` over unnamed parameters and one result**, followed by anything. -/
theorem frun_funcType_unnamed {ts : Array LToken} {i : Nat} {ps : List SType} {R : SType}
    {r : List Token}
    (h : (KL ts).drop i = .lparen :: (tyListToks ps ++ .rparen :: .arrow :: .ident R.name :: r)) :
    ∃ ft, frun (funcType ts) i = .ok (ft, i + 1 + (tyListToks ps).length + 1 + 2) ∧
      ft.params.map pview = ps.map (fun T => (none, T.full)) ∧ ft.results = [R.full] := by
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
  have h2 : (KL ts).drop (i + 1 + (tyListToks ps).length + 1) = .arrow :: .ident R.name :: r := by
    have := fdrop_add (l := tyListToks ps ++ [.rparen]) (r := .arrow :: .ident R.name :: r)
      (by rw [h1]; simp)
    simpa [Nat.add_assoc] using this
  have h3 := fdrop_succ h2
  have hv := frun_valType h3
  have hrs : ([:ts.size + 1] : Std.Legacy.Range).size = ts.size + 1 := by
    simp [Std.Legacy.Range.size]
  refine ⟨{ params := acc.toList, results := [R.full] }, ?_, by simpa using hacc, rfl⟩
  rw [funcType_eq]
  simp only [frun_bind, he, Std.Legacy.Range.forIn_eq_forIn_range', hrs, hloop,
    frun_accept_yes h2, ↓reduceIte, resultType, frun_peek h3,
    show (Token.ident R.name == Token.lparen) = false by simp, Bool.false_eq_true, hv, frun_pure]

theorem sType_reloc (T : SType) : relocValType Loc.dummy T.full = T.full := by cases T <;> rfl

theorem reloc_params : ∀ (qs : List (Located (Option Ident × ValType))) (ps : List SType),
    qs.map pview = ps.map (fun T => (none, T.full)) →
    qs.map (fun p => (⟨(p.desc.1.map (relocIdent Loc.dummy), relocValType Loc.dummy p.desc.2),
      Loc.dummy⟩ : Located (Option Ident × ValType))) =
      ps.map fun T => ⟨(none, T.full), Loc.dummy⟩
  | [], [], _ => rfl
  | q :: qs, T :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    obtain ⟨hq, hr⟩ := h
    refine ⟨?_, reloc_params qs ps hr⟩
    obtain ⟨⟨x, t⟩, l⟩ := q
    simp only [pview, Prod.mk.injEq, Option.map_eq_none_iff] at hq
    obtain ⟨rfl, rfl⟩ := hq
    simp [sType_reloc]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The declaration `type tn = fn(T₁, …, Tₖ) -> R;`** read by production `moduleField`. -/
theorem fieldCursor_typeDecl (tn : String) (ps : List SType) (R : SType) :
    FieldCursor (typeDeclToks tn ps R) 1 (typeDeclTarget tn ps R) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .type_ :: .ident tn :: .equal :: .fn :: (.lparen ::
      (tyListToks ps ++ .rparen :: .arrow :: .ident R.name :: .semi :: r)) := by
    rw [h]; simp [typeDeclToks]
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
  obtain ⟨ft, hft, hp, hr⟩ := frun_funcType_unnamed h4
  have h5 : (KL ts).drop (i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + 2) = .semi :: r := by
    have := fdrop_add (l := .lparen :: (tyListToks ps ++ [.rparen, .arrow, .ident R.name]))
      (r := .semi :: r) (by rw [h4]; simp)
    rw [show i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + 2 =
      i + 1 + 1 + 1 + 1 + (.lparen :: (tyListToks ps ++ [.rparen, .arrow, .ident R.name])).length
      by simp; omega]
    exact this
  obtain ⟨_, hsemi⟩ := frun_expect (w := "';'") h5
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + 2 + 1)
  refine ⟨⟨.type_ [⟨(⟨tn, l₀⟩, ⟨.func ft, none, true, none, none⟩), sp⟩], sp⟩, ?_, ?_⟩
  · have hlen : i + 1 + 1 + 1 + 1 + 1 + (tyListToks ps).length + 1 + 2 + 1 =
        i + (typeDeclToks tn ps R).length := by simp [typeDeclToks]; omega
    rw [← hlen]
    simp only [moduleField, frun_bind, hs, frun_peek h0, frun_peek2 h0, hpk2, ha0, hi,
      frun_accept_no (u := .colon) h2 (by simp), Bool.false_eq_true, ↓reduceIte, frun_peek2 h2,
      typeDefRest, he, frun_accept_no (u := .open_) h3 (by simp),
      frun_accept_no (u := .describes) h3 (by simp), frun_accept_no (u := .descriptor) h3 (by simp),
      compType, frun_peek h3, ha3, hft, hsemi, hsp, frun_pure]
    rfl
  · obtain ⟨qs, rs⟩ := ft
    simp only at hp hr
    subst hr
    simp [relocLocatedField, relocField, relocRecType, relocSubType, relocCompType, relocFuncType,
      relocIdent, typeDeclTarget, funcTypeOf, reloc_params qs ps hp, sType_reloc]

theorem typeDeclSeg_ok (tn : String) (ps : List SType) (R : SType) :
    (typeDeclSeg tn ps R).Ok :=
  ⟨⟨.type_, _, rfl, by simp, rfl⟩, by simp [typeDeclSeg, typeDeclToks]; omega,
    fieldCursor_typeDecl tn ps R⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
