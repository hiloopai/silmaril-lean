module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFieldRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTypeRoundTrip

@[expose] public section

/-! # Proofs: named function-type declarations round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

theorem sType_identOk (T : SType) (c : Char) (hc : c = ',' ∨ c = ')' ∨ c = ';') :
    IdentOk T.name c = true := by
  rcases hc with rfl | rfl | rfl <;> cases T <;> decide

theorem sType_head (T : SType) : ∃ c0 rest, T.name.toList = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  cases T <;> exact ⟨_, _, rfl, by decide, by decide⟩

theorem tyListText_cons_cons (T U : SType) (rest : List SType) :
    (tyListText (T :: U :: rest)).toList = T.name.toList ++ ',' :: ' ' :: (tyListText (U :: rest)).toList := by
  simp [tyListText, String.intercalate_cons_cons, String.toList_append]

theorem tyListText_head (U : SType) (rest : List SType) :
    ∃ c0 tl, (tyListText (U :: rest)).toList = c0 :: tl ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' := by
  obtain ⟨u0, ur, hul, hu1, hu2⟩ := sType_head U
  cases rest with
  | nil => exact ⟨u0, ur, by simp [tyListText, hul], hu1, hu2⟩
  | cons V rest' =>
    refine ⟨u0, ur ++ ',' :: ' ' :: (tyListText (V :: rest')).toList, ?_, hu1, hu2⟩
    rw [tyListText_cons_cons, hul]; simp

/-- **The type list**, followed by `)`, is one lexer run to `tyListToks ps`. -/
theorem seg_tyList {src : LexSource} : ∀ (ps : List SType) (pre post : List Char),
    src.chars.toList = pre ++ (tyListText ps).toList ++ ')' :: post →
    ∃ n, RunSeg src pre.length (pre.length + (tyListText ps).length) n (tyListToks ps)
  | [], pre, _, _ => ⟨0, (RunSeg.refl _).congr rfl (by simp [tyListText]) rfl rfl⟩
  | [T], pre, post, h => by
    have h' : src.chars.toList = pre ++ T.name.toList ++ ')' :: post := by simpa [tyListText] using h
    have s := seg_ident (sType_identOk T ')' (Or.inr (Or.inl rfl))) h'
    exact ⟨1, s.congr rfl (by simp [tyListText]) rfl (by simp [tyListToks])⟩
  | T :: U :: rest, pre, post, h => by
    rw [tyListText_cons_cons] at h
    obtain ⟨u0, tl, hU, hu1, hu2⟩ := tyListText_head U rest
    have s1 := seg_ident (src := src) (w := T.name) (c := ',') (pre := pre)
      (post := ' ' :: ((tyListText (U :: rest)).toList ++ ')' :: post))
      (sType_identOk T ',' (Or.inl rfl)) (by rw [h]; simp)
    have s2 := seg_fixed (src := src) (s := ",") (t := .comma) (c0 := ',') (rest := []) (c := ' ')
      (pre := pre ++ T.name.toList) (post := (tyListText (U :: rest)).toList ++ ')' :: post) rfl
      (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
    have s3 := seg_space (src := src) (pre := pre ++ T.name.toList ++ [',']) (d := u0)
      (post := tl ++ ')' :: post) (by rw [h, hU]; simp) hu1 hu2
    obtain ⟨n4, s4⟩ := seg_tyList (U :: rest) (pre ++ T.name.toList ++ [',', ' ']) post
      (by rw [h]; simp)
    have hTL : T.name.toList.length = T.name.length := String.length_toList
    simp only [List.length_append, List.length_cons, List.length_nil, hTL] at s1 s2 s3 s4
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4
      (by omega)).congr rfl ?_ rfl (by simp [tyListToks])⟩
    have e1 : (tyListText (T :: U :: rest)).length =
        (tyListText (T :: U :: rest)).toList.length := String.length_toList.symm
    have e2 : (tyListText (U :: rest)).length = (tyListText (U :: rest)).toList.length :=
      String.length_toList.symm
    rw [e1, tyListText_cons_cons, e2]
    simp [hTL]; omega

/-- The first scalar after `(`: `)` for no parameters, else the first type name's. -/
theorem tyListText_head_if (U : SType) (rest : List SType) :
    ∃ c0 tl, (tyListText (U :: rest)).toList = c0 :: tl ∧ (c0 = 'i' ∨ c0 = 'f') := by
  have hU : ∃ c0 ur, U.name.toList = c0 :: ur ∧ (c0 = 'i' ∨ c0 = 'f') := by
    cases U <;> exact ⟨_, _, rfl, by decide⟩
  obtain ⟨u0, ur, hul, hu⟩ := hU
  cases rest with
  | nil => exact ⟨u0, ur, by simp [tyListText, hul], hu⟩
  | cons V rest' =>
    refine ⟨u0, ur ++ ',' :: ' ' :: (tyListText (V :: rest')).toList, ?_, hu⟩
    rw [tyListText_cons_cons, hul]; simp

/-- The first scalar after `(`: `)` for no parameters, else the first type name's. -/
theorem after_lparen (ps : List SType) (post : List Char) :
    ∃ c tl, (tyListText ps).toList ++ ')' :: post = c :: tl ∧ (c = ')' ∨ c = 'i' ∨ c = 'f') := by
  cases ps with
  | nil => exact ⟨')', post, by simp [tyListText], Or.inl rfl⟩
  | cons U rest =>
    obtain ⟨c0, tl, htl, hc⟩ := tyListText_head_if U rest
    exact ⟨c0, tl ++ ')' :: post, by rw [htl]; simp, Or.inr hc⟩

theorem seg_lparen' {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ ['('] ++ c :: post) (hc : c = ')' ∨ c = 'i' ∨ c = 'f') :
    RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hc with rfl | rfl | rfl <;>
  exact seg_fixed (s := "(") (c0 := '(') (rest := []) rfl (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- **The declaration line** is a context-free lexer segment. -/
theorem textSeg_typeDecl (tn : String) (ps : List SType) (R : SType)
    (htn : IdentOk tn ' ' = true) :
    TextSeg (typeDeclText tn ps R) (typeDeclToks tn ps R) := by
  intro src pre X hX
  obtain ⟨n0, nr, hnl, hn1, hn2⟩ := identOk_head htn
  obtain ⟨r0, rr, hrl, hr1, hr2⟩ := sType_head R
  have hT : (typeDeclText tn ps R).toList = ['t', 'y', 'p', 'e'] ++ ' ' :: tn.toList ++
      ' ' :: '=' :: ' ' :: ['f', 'n'] ++ '(' :: (tyListText ps).toList ++ ')' :: ' ' ::
      ['-', '>'] ++ ' ' :: R.name.toList ++ [';', '\n'] := by
    simp [typeDeclText, String.toList_append]
  rw [hT] at hX
  let R6 : List Char := R.name.toList ++ ';' :: '\n' :: X
  let R5 : List Char := (tyListText ps).toList ++ ')' :: ' ' :: '-' :: '>' :: ' ' :: R6
  let R4 : List Char := tn.toList ++ ' ' :: '=' :: ' ' :: 'f' :: 'n' :: '(' :: R5
  let P1 : List Char := pre ++ ['t', 'y', 'p', 'e', ' '] ++ tn.toList
  let P2 : List Char := P1 ++ [' ', '=', ' ', 'f', 'n', '('] ++ (tyListText ps).toList
  let P3 : List Char := P2 ++ [')', ' ', '-', '>', ' '] ++ R.name.toList
  have e : src.chars.toList = pre ++ ['t', 'y', 'p', 'e'] ++ ' ' :: R4 := by
    rw [hX]; simp [R4, R5, R6]
  have s1 := seg_fixed (src := src) (s := "type") (t := .type_) (c0 := 't') (rest := ['y', 'p', 'e'])
    (c := ' ') (pre := pre) (post := R4) rfl (by decide) e (by decide) (by decide) (by decide)
    (by decide) (by simp)
  have s2 := seg_space (src := src) (pre := pre ++ ['t', 'y', 'p', 'e']) (d := n0)
    (post := nr ++ ' ' :: '=' :: ' ' :: 'f' :: 'n' :: '(' :: R5) (by rw [e]; simp [R4, hnl]) hn1 hn2
  have s3 := seg_ident (src := src) (w := tn) (c := ' ') (pre := pre ++ ['t', 'y', 'p', 'e', ' '])
    (post := '=' :: ' ' :: 'f' :: 'n' :: '(' :: R5) htn (by rw [e]; simp [R4])
  have s4 := seg_space (src := src) (pre := P1) (d := '=') (post := ' ' :: 'f' :: 'n' :: '(' :: R5)
    (by rw [e]; simp [P1, R4]) (by decide) (by decide)
  have s5 := seg_fixed (src := src) (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (pre := P1 ++ [' ']) (post := 'f' :: 'n' :: '(' :: R5) rfl (by decide) (by rw [e]; simp [P1, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s6 := seg_space (src := src) (pre := P1 ++ [' ', '=']) (d := 'f') (post := 'n' :: '(' :: R5)
    (by rw [e]; simp [P1, R4]) (by decide) (by decide)
  have s7 := seg_fixed (src := src) (s := "fn") (t := .fn) (c0 := 'f') (rest := ['n']) (c := '(')
    (pre := P1 ++ [' ', '=', ' ']) (post := R5) rfl (by decide) (by rw [e]; simp [P1, R4])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  obtain ⟨c8, tl8, h8, hc8⟩ := after_lparen ps (' ' :: '-' :: '>' :: ' ' :: R6)
  have s8 := seg_lparen' (src := src) (pre := P1 ++ [' ', '=', ' ', 'f', 'n']) (c := c8)
    (post := tl8) (by rw [e]; simp only [R4, R5, P1]; rw [← h8]; simp) hc8
  obtain ⟨n9, s9⟩ := seg_tyList (src := src) ps (P1 ++ [' ', '=', ' ', 'f', 'n', '('])
    (' ' :: '-' :: '>' :: ' ' :: R6) (by rw [e]; simp [P1, R4, R5])
  have s10 := seg_fixed (src := src) (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ' ')
    (pre := P2) (post := '-' :: '>' :: ' ' :: R6) rfl (by decide)
    (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s11 := seg_space (src := src) (pre := P2 ++ [')']) (d := '-') (post := '>' :: ' ' :: R6)
    (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide)
  have s12 := seg_fixed (src := src) (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
    (c := ' ') (pre := P2 ++ [')', ' ']) (post := R6) rfl (by decide)
    (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s13 := seg_space (src := src) (pre := P2 ++ [')', ' ', '-', '>']) (d := r0)
    (post := rr ++ ';' :: '\n' :: X) (by rw [e]; simp [P2, P1, R4, R5, R6, hrl]) hr1 hr2
  have s14 := seg_ident (src := src) (w := R.name) (c := ';') (pre := P2 ++ [')', ' ', '-', '>', ' '])
    (post := '\n' :: X) (sType_identOk R ';' (Or.inr (Or.inr rfl)))
    (by rw [e]; simp [P2, P1, R4, R5, R6])
  have s15 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := P3) (post := X) rfl (by decide) (by rw [e]; simp [P3, P2, P1, R4, R5, R6])
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s16 := RunSeg.skip (step_newline (src := src) (pre := P3 ++ [';']) (post := X)
    (by rw [e]; simp [P3, P2, P1, R4, R5, R6])) (by omega)
  have hnL : tn.toList.length = tn.length := String.length_toList
  have hRL : R.name.toList.length = R.name.length := String.length_toList
  have hLL : (tyListText ps).toList.length = (tyListText ps).length := String.length_toList
  simp only [P1, P2, P3, List.length_append, List.length_cons, List.length_nil, hnL, hRL, hLL]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16
  have hn0 : tn.length = nr.length + 1 := by rw [← hnL, hnl]; simp
  have hr0 : R.name.length = rr.length + 1 := by rw [← hRL, hrl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega)) s6 (by omega))
    s7 (by omega)) s8 (by omega)) s9 (by omega)) s10 (by omega)) s11 (by omega)) s12 (by omega))
    s13 (by omega)) s14 (by omega)) s15 (by omega)) s16 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl ?_⟩
  · have hl : (typeDeclText tn ps R).length = tn.length + (tyListText ps).length + R.name.length + 18 := by
      have e2 := congrArg List.length hT
      simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
      omega
    rw [hl]; omega
  · simp [typeDeclToks]

/-! ## Render, ASCII and the contract -/

theorem valType_sType (T : SType) : Render.valType T.full = .ok T.name := by cases T <;> rfl

theorem mapM_params (f : Located (Option Ident × ValType) → Except String String)
    (hf : ∀ T : SType, f ⟨(none, T.full), Loc.dummy⟩ = .ok T.name) : ∀ ps : List SType,
    (ps.map fun T => (⟨(none, T.full), Loc.dummy⟩ : Located (Option Ident × ValType))).mapM f =
      .ok (ps.map SType.name)
  | [] => rfl
  | T :: ps => by
    simp only [List.map_cons, List.mapM_cons, hf, mapM_params f hf ps]
    rfl

theorem render_typeDecl (tn : String) (ps : List SType) (R : SType) :
    Render.field (typeDeclTarget tn ps R).desc = .ok (typeDeclText tn ps R) := by
  simp only [typeDeclTarget, Render.field, Render.subType, Render.funcType, funcTypeOf,
    Render.resultType, valType_sType]
  simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    List.isEmpty_cons]
  rw [mapM_params _ (fun T => by simp [valType_sType])]
  apply congrArg Except.ok
  apply String.ext
  simp [typeDeclText, tyListText, String.toList_append, toString]

theorem asc_tyList : ∀ ps : List SType, ∀ c ∈ (tyListText ps).toList, c.toNat < 128
  | [] => by simp [tyListText]
  | [T] => by cases T <;> simp [tyListText] <;> decide
  | T :: U :: rest => by
    intro c hc
    rw [tyListText_cons_cons] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · revert c; cases T <;> decide
    · decide
    · decide
    · exact asc_tyList (U :: rest) c hc

theorem ascii_typeDecl (tn : String) (ps : List SType) (R : SType) (htn : IdentOk tn ' ' = true) :
    ∀ c ∈ (typeDeclText tn ps R).toList, c.toNat < 128 := by
  have hR : ∀ c ∈ R.name.toList, c.toNat < 128 := by cases R <;> decide
  refine asc_append (asc_append (asc_append (asc_append (asc_append (asc_append ?_
    (identOk_ascii htn)) ?_) (asc_tyList ps)) ?_) hR) ?_ <;> decide

theorem fieldRT_typeDecl (tn : String) (ps : List SType) (R : SType)
    (htn : IdentOk tn ' ' = true) : FieldRT (typeDeclSeg tn ps R) (typeDeclText tn ps R) :=
  ⟨render_typeDecl tn ps R, ascii_typeDecl tn ps R htn, textSeg_typeDecl tn ps R htn,
    typeDeclSeg_ok tn ps R⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip in
theorem parseString_render_mixedDecl (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (MixedFnRT p ∨ p = (Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Seg,
        Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Text)) ∨
      ∃ tn ps R, IdentOk tn ' ' = true ∧ p = (typeDeclSeg tn ps R, typeDeclText tn ps R)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with (hm | rfl) | ⟨tn, ps, R, htn, rfl⟩
  · rcases hm with hm | ⟨i, name, b, rfl⟩
    · rcases hm with hm | ⟨isMut, g, b, hg, rfl⟩
      · rcases hm with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ |
          ⟨isMut, g, b, hg, rfl⟩
        · exact
            Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_fnImport m f t hf ht
        · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_globalImport
            m isMut g T hg
        · exact GlobalRoundTrip.fieldRT_i32Global isMut g b hg
      · exact GlobalI64RoundTrip.fieldRT_i64Global isMut g b hg
    · exact FnRoundTrip.fieldRT_constFn i name b
  · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.fieldRT_typeI32
  · exact fieldRT_typeDecl tn ps R htn

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
