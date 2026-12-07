module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeResRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTypeRoundTrip

@[expose] public section

/-! # Proofs: declarations with named or unnamed parameters round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip

theorem names_cons {p : PItem} {ps : List PItem} (h : NamesOk (p :: ps)) : NamesOk ps :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem names_head {x : String} {T : SType} {ps : List PItem} (h : NamesOk ((some x, T) :: ps)) :
    IdentOk x ':' = true := h _ (List.mem_cons_self ..) x rfl

/-- **One parameter**, before `,` or `)`. -/
theorem seg_pItem {src : LexSource} (p : PItem) (hn : ∀ x, p.1 = some x → IdentOk x ':' = true)
    {pre post : List Char} {c : Char} (hc : c = ',' ∨ c = ')')
    (h : src.chars.toList = pre ++ (pItemText p).toList ++ c :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (pItemText p).length) n (pItemToks p) := by
  have hT : ∀ T : SType, IdentOk T.name c = true := fun T => by
    rcases hc with rfl | rfl
    · exact sType_identOk T ',' (Or.inl rfl)
    · exact sType_identOk T ')' (Or.inr (Or.inl rfl))
  obtain ⟨x, T⟩ := p
  cases x with
  | none =>
    exact ⟨1, (seg_ident (hT T) (by simpa [pItemText] using h)).congr rfl (by simp [pItemText])
      rfl (by simp [pItemToks])⟩
  | some x =>
    have hx := hn x rfl
    obtain ⟨t0, tr, htl, ht1, ht2⟩ := sType_head T
    have h' : src.chars.toList = pre ++ x.toList ++ ':' :: ' ' :: (T.name.toList ++ c :: post) := by
      rw [h]; simp [pItemText, String.toList_append]
    have s1 := seg_ident (src := src) (w := x) (c := ':') (pre := pre)
      (post := ' ' :: (T.name.toList ++ c :: post)) hx h'
    have s2 := seg_fixed (src := src) (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (pre := pre ++ x.toList) (post := T.name.toList ++ c :: post) rfl (by decide)
      (by rw [h']; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
    have s3 := seg_space (src := src) (pre := pre ++ x.toList ++ [':']) (d := t0)
      (post := tr ++ c :: post) (by rw [h', htl]; simp) ht1 ht2
    have s4 := seg_ident (src := src) (w := T.name) (c := c) (pre := pre ++ x.toList ++ [':', ' '])
      (post := post) (hT T) (by rw [h']; simp)
    have hxL : x.toList.length = x.length := String.length_toList
    have hTL : T.name.toList.length = T.name.length := String.length_toList
    simp only [List.length_append, List.length_cons, List.length_nil, hxL] at s1 s2 s3 s4
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4
      (by omega)).congr rfl ?_ rfl (by simp [pItemToks])⟩
    have : (pItemText (some x, T)).length = x.length + T.name.length + 2 := by
      have e1 : (pItemText (some x, T)).length = (pItemText (some x, T)).toList.length :=
        String.length_toList.symm
      rw [e1]; simp [pItemText, String.toList_append, hxL, hTL]; omega
    omega

theorem pListText_cons_cons (p q : PItem) (rest : List PItem) :
    (pListText (p :: q :: rest)).toList =
      (pItemText p).toList ++ ',' :: ' ' :: (pListText (q :: rest)).toList := by
  simp [pListText, String.intercalate_cons_cons, String.toList_append]

/-- The first scalar of a parameter: not a space, tab or backslash. -/
theorem pItem_head (p : PItem) (hn : ∀ x, p.1 = some x → IdentOk x ':' = true) :
    ∃ c0 tl, (pItemText p).toList = c0 :: tl ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' ∧ c0 ≠ '\\' := by
  obtain ⟨x, T⟩ := p
  cases x with
  | none => cases T <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩
  | some x =>
    have hx := hn x rfl
    obtain ⟨c0, rest, hxl, h1, h2⟩ := identOk_head hx
    refine ⟨c0, rest ++ (": " ++ T.name).toList, by simp [pItemText, String.toList_append, hxl],
      h1, h2, ?_⟩
    unfold IdentOk at hx
    rw [hxl] at hx
    simp only [Bool.and_eq_true] at hx
    have hs : idStart c0 = true := hx.1.1.1.1.1.1.2
    rintro rfl
    simp [idStart, Identifier.asciiStart] at hs

theorem pListText_head (p : PItem) (rest : List PItem) (hn : NamesOk (p :: rest)) :
    ∃ c0 tl, (pListText (p :: rest)).toList = c0 :: tl ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' ∧ c0 ≠ '\\' := by
  obtain ⟨c0, tl, hl, h1, h2, h3⟩ := pItem_head p (hn p (List.mem_cons_self ..))
  cases rest with
  | nil => exact ⟨c0, tl, by simp [pListText, hl], h1, h2, h3⟩
  | cons q rest' =>
    refine ⟨c0, tl ++ ',' :: ' ' :: (pListText (q :: rest')).toList, ?_, h1, h2, h3⟩
    rw [pListText_cons_cons, hl]; simp

/-- **The parameter list**, followed by `)`. -/
theorem seg_pList {src : LexSource} : ∀ (ps : List PItem) (pre post : List Char), NamesOk ps →
    src.chars.toList = pre ++ (pListText ps).toList ++ ')' :: post →
    ∃ n, RunSeg src pre.length (pre.length + (pListText ps).length) n (pListToks ps)
  | [], pre, _, _, _ => ⟨0, (RunSeg.refl _).congr rfl (by simp [pListText]) rfl rfl⟩
  | [p], pre, post, hn, h => by
    obtain ⟨n, s⟩ := seg_pItem p (hn p (List.mem_cons_self ..)) (Or.inr rfl)
      (pre := pre) (post := post) (by simpa [pListText] using h)
    exact ⟨n, s.congr rfl (by simp [pListText]) rfl (by simp [pListToks])⟩
  | p :: q :: rest, pre, post, hn, h => by
    rw [pListText_cons_cons] at h
    obtain ⟨u0, tl, hU, hu1, hu2, -⟩ := pListText_head q rest (names_cons hn)
    obtain ⟨n1, s1⟩ := seg_pItem p (hn p (List.mem_cons_self ..)) (Or.inl rfl) (pre := pre)
      (post := ' ' :: ((pListText (q :: rest)).toList ++ ')' :: post)) (by rw [h]; simp)
    have s2 := seg_fixed (src := src) (s := ",") (t := .comma) (c0 := ',') (rest := []) (c := ' ')
      (pre := pre ++ (pItemText p).toList) (post := (pListText (q :: rest)).toList ++ ')' :: post)
      rfl (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
    have s3 := seg_space (src := src) (pre := pre ++ (pItemText p).toList ++ [',']) (d := u0)
      (post := tl ++ ')' :: post) (by rw [h, hU]; simp) hu1 hu2
    obtain ⟨n4, s4⟩ := seg_pList (q :: rest) (pre ++ (pItemText p).toList ++ [',', ' ']) post
      (names_cons hn) (by rw [h]; simp)
    have hPL : (pItemText p).toList.length = (pItemText p).length := String.length_toList
    simp only [List.length_append, List.length_cons, List.length_nil, hPL] at s1 s2 s3 s4
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4
      (by omega)).congr rfl ?_ rfl (by simp [pListToks])⟩
    have e1 : (pListText (p :: q :: rest)).length =
        (pListText (p :: q :: rest)).toList.length := String.length_toList.symm
    have e2 : (pListText (q :: rest)).length = (pListText (q :: rest)).toList.length :=
      String.length_toList.symm
    rw [e1, pListText_cons_cons, e2]
    simp [hPL]; omega

/-- `(` before any scalar other than a backslash. -/
theorem seg_lparen_any {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ ['('] ++ c :: post) (hc : c ≠ '\\') :
    RunSeg src pre.length (pre.length + 1) 1 [.lparen] :=
  seg_fixed (s := "(") (c0 := '(') (rest := []) rfl (by decide) h (by decide) (by simpa using hc)
    (by simp [NoLonger, fixedTokens, List.isPrefixOf])
    (by simp [IdentShort, idStart, Identifier.asciiStart]) (by simp)

theorem after_lparenP (ps : List PItem) (hn : NamesOk ps) (post : List Char) :
    ∃ c tl, (pListText ps).toList ++ ')' :: post = c :: tl ∧ c ≠ '\\' := by
  cases ps with
  | nil => exact ⟨')', post, by simp [pListText], by decide⟩
  | cons p rest =>
    obtain ⟨c0, tl, hl, -, -, h3⟩ := pListText_head p rest hn
    exact ⟨c0, tl ++ ')' :: post, by rw [hl]; simp, h3⟩

/-- The declaration head `type tn = fn(p₁, …, pₖ)`. -/
def headPText (tn : String) (ps : List PItem) : String :=
  "type " ++ tn ++ " = fn(" ++ pListText ps ++ ")"

def headPToks (tn : String) (ps : List PItem) : List Token :=
  [.type_, .ident tn, .equal, .fn, .lparen] ++ pListToks ps ++ [.rparen]

/-- **The head**, followed by a space or `;`. -/
theorem seg_headP {src : LexSource} (tn : String) (ps : List PItem) (htn : IdentOk tn ' ' = true) (hn : NamesOk ps)
    {pre post : List Char} {c : Char} (hc : c = ' ' ∨ c = ';')
    (hX : src.chars.toList = pre ++ (headPText tn ps).toList ++ c :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (headPText tn ps).length) n (headPToks tn ps) := by
  obtain ⟨n0, nr, hnl, hn1, hn2⟩ := identOk_head htn
  have hT : (headPText tn ps).toList = ['t', 'y', 'p', 'e'] ++ ' ' :: tn.toList ++
      ' ' :: '=' :: ' ' :: ['f', 'n'] ++ '(' :: (pListText ps).toList ++ [')'] := by
    simp [headPText, String.toList_append]
  rw [hT] at hX
  let R5 : List Char := (pListText ps).toList ++ ')' :: c :: post
  let R4 : List Char := tn.toList ++ ' ' :: '=' :: ' ' :: 'f' :: 'n' :: '(' :: R5
  let P1 : List Char := pre ++ ['t', 'y', 'p', 'e', ' '] ++ tn.toList
  let P2 : List Char := P1 ++ [' ', '=', ' ', 'f', 'n', '('] ++ (pListText ps).toList
  have e : src.chars.toList = pre ++ ['t', 'y', 'p', 'e'] ++ ' ' :: R4 := by
    rw [hX]; simp [R4, R5]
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
  obtain ⟨c8, tl8, h8, hc8⟩ := after_lparenP ps hn (c :: post)
  have s8 := seg_lparen_any (src := src) (pre := P1 ++ [' ', '=', ' ', 'f', 'n']) (c := c8)
    (post := tl8) (by rw [e]; simp only [R4, R5, P1]; rw [← h8]; simp) hc8
  obtain ⟨n9, s9⟩ := seg_pList (src := src) ps (P1 ++ [' ', '=', ' ', 'f', 'n', '('])
    (c :: post) hn (by rw [e]; simp [P1, R4, R5])
  have s10 : RunSeg src P2.length (P2.length + 1) 1 [.rparen] := by
    rcases hc with rfl | rfl
    · exact seg_fixed (s := ")") (c0 := ')') (rest := []) (c := ' ') (pre := P2) (post := post) rfl
        (by decide) (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide)
        (by decide) (by simp)
    · exact seg_fixed (s := ")") (c0 := ')') (rest := []) (c := ';') (pre := P2) (post := post) rfl
        (by decide) (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide)
        (by decide) (by simp)
  have hnL : tn.toList.length = tn.length := String.length_toList
  have hLL : (pListText ps).toList.length = (pListText ps).length := String.length_toList
  simp only [P1, P2, List.length_append, List.length_cons, List.length_nil, hnL, hLL]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  have hn0 : tn.length = nr.length + 1 := by rw [← hnL, hnl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega))
    s6 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega)) s10 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl (by simp [headPToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
  omega


/-- **The whole declaration line** is a context-free lexer segment. -/
theorem textSeg_typeDeclP (tn : String) (ps : List PItem) (rs : List SType)
    (htn : IdentOk tn ' ' = true) (hn : NamesOk ps) :
    TextSeg (typeDeclPText tn ps rs) (typeDeclPToks tn ps rs) := by
  intro src pre X hX
  have hT : (typeDeclPText tn ps rs).toList =
      (headPText tn ps).toList ++ (resListText rs).toList ++ [';', '\n'] := by
    simp [typeDeclPText, headPText, String.toList_append]
  rw [hT] at hX
  obtain ⟨c, tl, hc, hc'⟩ := resListText_head rs ('\n' :: X)
  obtain ⟨n1, s1⟩ := seg_headP (src := src) tn ps htn hn (pre := pre) (post := tl) hc'
    (by rw [hX, ← hc]; simp)
  obtain ⟨n2, s2⟩ := seg_resTail (src := src) rs (pre := pre ++ (headPText tn ps).toList) (X := X)
    (by rw [hX]; simp)
  have hHL : (headPText tn ps).toList.length = (headPText tn ps).length := String.length_toList
  simp only [List.length_append, hHL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl (by simp [typeDeclPToks, headPToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
  omega

/-! ## Render, ASCII and the contract -/

theorem mapM_pItems (f : Located (Option Ident × ValType) → Except String String)
    (hf : ∀ p : PItem, f (pItemLoc p) = .ok (pItemText p)) : ∀ ps : List PItem,
    (ps.map pItemLoc).mapM f = .ok (ps.map pItemText)
  | [] => rfl
  | p :: ps => by
    simp only [List.map_cons, List.mapM_cons, hf, mapM_pItems f hf ps]
    rfl

theorem render_typeDeclP (tn : String) (ps : List PItem) (rs : List SType) :
    Render.field (typeDeclPTarget tn ps rs).desc = .ok (typeDeclPText tn ps rs) := by
  have hm : ∀ qs : List SType, (qs.map SType.full).mapM Render.valType = .ok (qs.map SType.name) := by
    intro qs; induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.map_cons, List.mapM_cons, valType_sType, ih]; rfl
  match rs with
  | [] =>
    simp only [typeDeclPTarget, Render.field, Render.subType, Render.funcType, funcTypeP,
      List.map_nil, List.isEmpty_nil]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_pItems _ (fun p => by
      obtain ⟨x, T⟩ := p
      cases x <;> simp [pItemLoc, pItemText, valType_sType, toString])]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclPText, resListText, pListText, String.toList_append, toString]
  | [R] =>
    simp only [typeDeclPTarget, Render.field, Render.subType, Render.funcType, funcTypeP,
      List.map_cons, List.map_nil, List.isEmpty_cons, Render.resultType, valType_sType]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_pItems _ (fun p => by
      obtain ⟨x, T⟩ := p
      cases x <;> simp [pItemLoc, pItemText, valType_sType, toString])]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclPText, resListText, pListText, String.toList_append, toString]
  | R :: S :: rest =>
    simp only [typeDeclPTarget, Render.field, Render.subType, Render.funcType, funcTypeP,
      List.map_cons, List.isEmpty_cons, Render.resultType]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_pItems _ (fun p => by
      obtain ⟨x, T⟩ := p
      cases x <;> simp [pItemLoc, pItemText, valType_sType, toString])]
    have := hm (R :: S :: rest)
    simp only [List.map_cons] at this
    simp only [this]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclPText, resListText, pListText, tyListText, String.toList_append, toString]

theorem asc_pItem (p : PItem) (hn : ∀ x, p.1 = some x → IdentOk x ':' = true) :
    ∀ c ∈ (pItemText p).toList, c.toNat < 128 := by
  obtain ⟨x, T⟩ := p
  have hT : ∀ c ∈ T.name.toList, c.toNat < 128 := by cases T <;> decide
  cases x with
  | none => exact hT
  | some x => exact asc_append (asc_append (identOk_ascii (hn x rfl)) (by decide)) hT

theorem asc_pList : ∀ ps : List PItem, NamesOk ps → ∀ c ∈ (pListText ps).toList, c.toNat < 128
  | [], _ => by simp [pListText]
  | [p], hn => by
    simpa [pListText] using asc_pItem p (hn p (List.mem_cons_self ..))
  | p :: q :: rest, hn => by
    intro c hc
    rw [pListText_cons_cons] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · exact asc_pItem p (hn p (List.mem_cons_self ..)) c hc
    · decide
    · decide
    · exact asc_pList (q :: rest) (names_cons hn) c hc

theorem ascii_typeDeclP (tn : String) (ps : List PItem) (rs : List SType)
    (htn : IdentOk tn ' ' = true) (hn : NamesOk ps) :
    ∀ c ∈ (typeDeclPText tn ps rs).toList, c.toNat < 128 := by
  have hr : ∀ c ∈ (resListText rs).toList, c.toNat < 128 := by
    match rs with
    | [] => simp [resListText]
    | [R] =>
      have hR : ∀ c ∈ R.name.toList, c.toNat < 128 := by cases R <;> decide
      exact asc_append (by decide) hR
    | R :: S :: rest =>
      exact asc_append (asc_append (by decide) (asc_tyList _)) (by decide)
  refine asc_append (asc_append (asc_append (asc_append (asc_append (asc_append ?_
    (identOk_ascii htn)) ?_) (asc_pList ps hn)) ?_) hr) ?_ <;> decide

theorem fieldRT_typeDeclP (tn : String) (ps : List PItem) (rs : List SType)
    (htn : IdentOk tn ' ' = true) (hn : NamesOk ps) :
    FieldRT (typeDeclPSeg tn ps rs) (typeDeclPText tn ps rs) :=
  ⟨render_typeDeclP tn ps rs, ascii_typeDeclP tn ps rs htn hn, textSeg_typeDeclP tn ps rs htn hn,
    typeDeclPSeg_ok tn ps rs⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip in
theorem parseString_render_mixedDeclP (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, (((MixedFnRT p ∨
        p = (Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Seg,
          Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Text)) ∨
      ∃ tn ps R, IdentOk tn ' ' = true ∧ p = (typeDeclSeg tn ps R, typeDeclText tn ps R)) ∨
      ∃ tn ps rs, IdentOk tn ' ' = true ∧ p = (typeDeclRSeg tn ps rs, typeDeclRText tn ps rs)) ∨
      ∃ tn ps rs, IdentOk tn ' ' = true ∧ NamesOk ps ∧
        p = (typeDeclPSeg tn ps rs, typeDeclPText tn ps rs)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with ((hold | ⟨tn, ps, R, htn, rfl⟩) | ⟨tn, ps, rs, htn, rfl⟩) |
    ⟨tn, ps, rs, htn, hn, rfl⟩
  · rcases hold with hm | rfl
    · rcases hm with hm | ⟨i, name, b, rfl⟩
      · rcases hm with hm | ⟨isMut, g, b, hg, rfl⟩
        · rcases hm with ⟨m, f, t, hf, ht, rfl⟩ | ⟨m, isMut, g, T, hg, rfl⟩ |
            ⟨isMut, g, b, hg, rfl⟩
          · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_fnImport
              m f t hf ht
          · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.fieldRT_globalImport
              m isMut g T hg
          · exact GlobalRoundTrip.fieldRT_i32Global isMut g b hg
        · exact GlobalI64RoundTrip.fieldRT_i64Global isMut g b hg
      · exact FnRoundTrip.fieldRT_constFn i name b
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.fieldRT_typeI32
  · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip.fieldRT_typeDecl
      tn ps R htn
  · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.fieldRT_typeDeclR
      tn ps rs htn
  · exact fieldRT_typeDeclP tn ps rs htn hn

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip
