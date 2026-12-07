module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms

@[expose] public section

/-! # Proofs: single-import field cursors -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse

theorem frun_funDecl_use {ts : Array LToken} {i s : Nat} {f t : String} {r : List Token}
    (h : (KL ts).drop i = .ident f :: .colon :: .ident t :: .semi :: r) :
    ∃ l₁ l₂, frun (funDecl ts s) i = .ok ((⟨f, l₁⟩, some ⟨t, l₂⟩, none, false), i + 3) := by
  obtain ⟨l₁, hf⟩ := frun_ident h
  have h1 := fdrop_succ h
  have h2 := fdrop_succ h1
  obtain ⟨l₂, ht⟩ := frun_ident h2
  have h3 := fdrop_succ h2
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1)
  refine ⟨l₁, l₂, ?_⟩
  simp only [funDecl, frun_bind, hf, frun_accept_no (u := .bang) h1 (by simp),
    frun_accept_yes h1, ↓reduceIte, frun_accept_no (u := .bang) h2 (by simp), ht, frun_pure,
    frun_peek h3, show (Token.semi == Token.lparen) = false by decide, Bool.false_eq_true, hsp,
    Bool.and_false, declSign, liftE, Bool.or_false]

theorem frun_importItem_fn {ts : Array LToken} {i n : Nat} {f t : String} {r : List Token}
    (h : (KL ts).drop i = .fn :: .ident f :: .colon :: .ident t :: .semi :: r) :
    ∃ l₁ l₂ sp, frun (importItem ts (n + 1 + 1)) i =
      .ok (⟨ImportDecl.mk ⟨f, l₁⟩ (.func (some ⟨t, l₂⟩) none false) [], sp⟩, i + 5) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  obtain ⟨l₁, l₂, hfd⟩ := frun_funDecl_use (s := s) (fdrop_succ h)
  have h4 : (KL ts).drop (i + 1 + 3) = .semi :: r := by
    rw [← List.drop_drop, ← List.drop_drop, h]; rfl
  obtain ⟨le, he⟩ := frun_expect (w := "';'") h4
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 3 + 1)
  refine ⟨l₁, l₂, sp, ?_⟩
  simp only [importItem, frun_bind, hs, frun_attrList_none (n := n) h (by simp), hpk, htok, ha,
    hfd, frun_pure, he, hsp]

theorem frun_importItem_global {ts : Array LToken} {i n : Nat} {isMut : Bool} {g : String}
    {T : SType} {r : List Token}
    (h : (KL ts).drop i = mutTok isMut :: .ident g :: .colon :: .ident T.name :: .semi :: r) :
    ∃ l₁ sp, frun (importItem ts (n + 1 + 1)) i =
      .ok (⟨ImportDecl.mk ⟨g, l₁⟩ (.global isMut T.full) [], sp⟩, i + 5) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt, hpk, htok⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt', ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  obtain ⟨l₁, hg⟩ := frun_ident h1
  have h2 := fdrop_succ h1
  obtain ⟨lc, hc⟩ := frun_expect (w := "':'") h2
  have h3 := fdrop_succ h2
  have hv := frun_valType h3
  have h4 := fdrop_succ h3
  obtain ⟨le, he⟩ := frun_expect (w := "';'") h4
  obtain ⟨sp, hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + 1 + 1 + 1)
  refine ⟨l₁, sp, ?_⟩
  cases isMut <;>
  · simp only [mutTok] at h htok
    simp only [importItem, frun_bind, hs, frun_attrList_none (n := n) h (by simp), hpk, htok, ha,
      hg, hc, hv, he, hsp, frun_pure]
    rfl

theorem moduleField_import {ts : Array LToken} {i k : Nat} {m : List UInt8} {u v : Token}
    {r : List Token} {d : ImportDecl} {w : Nat}
    (h : (KL ts).drop i = .import_ :: .string m :: u :: v :: r) (hu : u ≠ .lbrace)
    {sp : Loc}
    (hd : frun (importItem ts (k + 1 + 1)) (i + 1 + 1) = .ok (⟨d, sp⟩, i + 1 + 1 + w)) :
    ∃ lm sp', frun (moduleField ts (k + 3)) i =
      .ok (.plain ⟨.import_ ⟨m, lm⟩ ⟨d, sp⟩, sp'⟩, i + 1 + 1 + w) := by
  obtain ⟨s, hs⟩ := frun_startPos ts i
  obtain ⟨lt1, hpk1, htok1⟩ := frun_tokAt (k := 0) h rfl
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h rfl
  obtain ⟨la, ha, _⟩ := frun_advance h
  have h1 := fdrop_succ h
  obtain ⟨lm, hpm, htm⟩ := frun_tokAt (k := 0) h1 rfl
  obtain ⟨lb, hb, _⟩ := frun_advance h1
  have h2 := fdrop_succ h1
  obtain ⟨sp', hsp⟩ := frun_spanFrom ts s (i + 1 + 1 + w)
  refine ⟨lm.loc, sp', ?_⟩
  have hp : frun (peek ts) i = .ok (.import_, i) := frun_peek h
  have hp2 : frun (peek2 ts) i = .ok (.string m, i) := frun_peek2 h
  rw [show k + 3 = (k + 1 + 1) + 1 by omega]
  simp only [moduleField, frun_bind, hs, hp, hp2, hpk2, ha, hpm, htm, hb,
    frun_accept_no h2 hu, Bool.false_eq_true, ↓reduceIte, hd, hsp, frun_pure]

theorem fieldCursor_fnImport (m : List UInt8) (f t : String) :
    FieldCursor (fnImportToks m f t) 3 (fnImportTarget m f t) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .import_ :: .string m :: .fn :: .ident f ::
      (.colon :: .ident t :: .semi :: r) := by rw [h]; rfl
  have h2 : (KL ts).drop (i + 1 + 1) = .fn :: .ident f :: .colon :: .ident t :: .semi :: r :=
    fdrop_succ (fdrop_succ h0)
  obtain ⟨l₁, l₂, sp, hi⟩ := frun_importItem_fn (n := k) h2
  obtain ⟨lm, sp', hmf⟩ := moduleField_import (k := k) (w := 5) h0 (by simp) hi
  refine ⟨_, hmf, ?_⟩
  simp [relocLocatedField, relocField, relocLocated, relocImportDecl, relocImportKind,
    relocIdent, fnImportTarget]

theorem fieldCursor_globalImport (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    FieldCursor (globalImportToks m isMut g T) 3 (globalImportTarget m isMut g T) := by
  intro ts i k r h
  have h0 : (KL ts).drop i = .import_ :: .string m :: mutTok isMut :: .ident g ::
      (.colon :: .ident T.name :: .semi :: r) := by rw [h]; rfl
  have h2 : (KL ts).drop (i + 1 + 1) = mutTok isMut :: .ident g :: .colon :: .ident T.name ::
      .semi :: r := fdrop_succ (fdrop_succ h0)
  obtain ⟨l₁, sp, hi⟩ := frun_importItem_global (n := k) h2
  obtain ⟨lm, sp', hmf⟩ := moduleField_import (k := k) (w := 5) h0
    (by cases isMut <;> simp [mutTok]) hi
  refine ⟨_, hmf, ?_⟩
  simp [relocLocatedField, relocField, relocLocated, relocImportDecl, relocImportKind,
    relocIdent, globalImportTarget]
  cases T <;> rfl

theorem fnImportSeg_ok (m : List UInt8) (f t : String) : (fnImportSeg m f t).Ok :=
  ⟨⟨.import_, _, rfl, by simp, rfl⟩, by simp [fnImportSeg, fnImportToks],
    fieldCursor_fnImport m f t⟩

theorem globalImportSeg_ok (m : List UInt8) (isMut : Bool) (g : String) (T : SType) :
    (globalImportSeg m isMut g T).Ok :=
  ⟨⟨.import_, _, rfl, by simp, rfl⟩, by simp [globalImportSeg, globalImportToks],
    fieldCursor_globalImport m isMut g T⟩

/-- One field of the mixed family: a function import, a global import, an `f64` global, or an
exported constant `i32` function. -/
def MixedSeg (s : FieldSeg) : Prop :=
  (∃ m f t, s = fnImportSeg m f t) ∨ (∃ m isMut g T, s = globalImportSeg m isMut g T) ∨
    (∃ isMut x neg mag, s = f64GlobalSeg isMut x neg mag) ∨ (∃ i name b, s = constFnSeg i name b)

theorem parseTokens_mixed {ts : Array LToken} {segs : List FieldSeg}
    (hs : ∀ s ∈ segs, MixedSeg s) (h : KL ts = segsToks segs ++ [.eof]) :
    ∃ p, parseTokens ts = .ok p ∧ relocModule Loc.dummy p = segs.map FieldSeg.target := by
  refine parseTokens_fieldSeq h (fun s hm => ?_)
  rcases hs s hm with ⟨m, f, t, rfl⟩ | ⟨m, isMut, g, T, rfl⟩ | ⟨isMut, x, neg, mag, rfl⟩ |
    ⟨i, name, b, rfl⟩
  · exact fnImportSeg_ok m f t
  · exact globalImportSeg_ok m isMut g T
  · exact f64GlobalSeg_ok isMut x neg mag
  · exact constFnSeg_ok i name b

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
