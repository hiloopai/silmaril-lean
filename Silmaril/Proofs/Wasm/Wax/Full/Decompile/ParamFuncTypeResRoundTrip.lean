module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamTypeRoundTrip

@[expose] public section

/-! # Proofs: declarations with any number of results round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeRoundTrip

/-- The declaration head `type tn = fn(T₁, …, Tₖ)`. -/
def headText (tn : String) (ps : List SType) : String :=
  "type " ++ tn ++ " = fn(" ++ tyListText ps ++ ")"

def headToks (tn : String) (ps : List SType) : List Token :=
  [.type_, .ident tn, .equal, .fn, .lparen] ++ tyListToks ps ++ [.rparen]

/-- **The head**, followed by a space or `;`. -/
theorem seg_head {src : LexSource} (tn : String) (ps : List SType) (htn : IdentOk tn ' ' = true)
    {pre post : List Char} {c : Char} (hc : c = ' ' ∨ c = ';')
    (hX : src.chars.toList = pre ++ (headText tn ps).toList ++ c :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (headText tn ps).length) n (headToks tn ps) := by
  obtain ⟨n0, nr, hnl, hn1, hn2⟩ := identOk_head htn
  have hT : (headText tn ps).toList = ['t', 'y', 'p', 'e'] ++ ' ' :: tn.toList ++
      ' ' :: '=' :: ' ' :: ['f', 'n'] ++ '(' :: (tyListText ps).toList ++ [')'] := by
    simp [headText, String.toList_append]
  rw [hT] at hX
  let R5 : List Char := (tyListText ps).toList ++ ')' :: c :: post
  let R4 : List Char := tn.toList ++ ' ' :: '=' :: ' ' :: 'f' :: 'n' :: '(' :: R5
  let P1 : List Char := pre ++ ['t', 'y', 'p', 'e', ' '] ++ tn.toList
  let P2 : List Char := P1 ++ [' ', '=', ' ', 'f', 'n', '('] ++ (tyListText ps).toList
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
  obtain ⟨c8, tl8, h8, hc8⟩ := after_lparen ps (c :: post)
  have s8 := seg_lparen' (src := src) (pre := P1 ++ [' ', '=', ' ', 'f', 'n']) (c := c8)
    (post := tl8) (by rw [e]; simp only [R4, R5, P1]; rw [← h8]; simp) hc8
  obtain ⟨n9, s9⟩ := seg_tyList (src := src) ps (P1 ++ [' ', '=', ' ', 'f', 'n', '('])
    (c :: post) (by rw [e]; simp [P1, R4, R5])
  have s10 : RunSeg src P2.length (P2.length + 1) 1 [.rparen] := by
    rcases hc with rfl | rfl
    · exact seg_fixed (s := ")") (c0 := ')') (rest := []) (c := ' ') (pre := P2) (post := post) rfl
        (by decide) (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide)
        (by decide) (by simp)
    · exact seg_fixed (s := ")") (c0 := ')') (rest := []) (c := ';') (pre := P2) (post := post) rfl
        (by decide) (by rw [e]; simp [P2, P1, R4, R5]) (by decide) (by decide) (by decide)
        (by decide) (by simp)
  have hnL : tn.toList.length = tn.length := String.length_toList
  have hLL : (tyListText ps).toList.length = (tyListText ps).length := String.length_toList
  simp only [P1, P2, List.length_append, List.length_cons, List.length_nil, hnL, hLL]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  have hn0 : tn.length = nr.length + 1 := by rw [← hnL, hnl]; simp
  have := RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega))
    s6 (by omega)) s7 (by omega)) s8 (by omega)) s9 (by omega)) s10 (by omega)
  refine ⟨_, this.congr rfl ?_ rfl (by simp [headToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
  omega

theorem seg_semiNl {src : LexSource} {pre X : List Char}
    (h : src.chars.toList = pre ++ [';', '\n'] ++ X) :
    RunSeg src pre.length (pre.length + 2) 2 [.semi] := by
  have s1 := seg_fixed (src := src) (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
    (pre := pre) (post := X) rfl (by decide) (by rw [h]; simp) (by decide) (by decide) (by decide)
    (by decide) (by simp)
  have s2 := RunSeg.skip (step_newline (src := src) (pre := pre ++ [';']) (post := X)
    (by rw [h]; simp)) (by omega)
  simp only [List.length_append, List.length_cons, List.length_nil] at s1 s2
  exact (RunSeg.seq s1 s2 (by omega)).congr rfl (by omega) rfl rfl

/-- **The results and the closing `;` and newline.** -/
theorem seg_resTail {src : LexSource} (rs : List SType) {pre X : List Char}
    (h : src.chars.toList = pre ++ (resListText rs).toList ++ ';' :: '\n' :: X) :
    ∃ n, RunSeg src pre.length (pre.length + (resListText rs).length + 2) n
      (resListToks rs ++ [.semi]) := by
  match rs, h with
  | [], h =>
    exact ⟨2, (seg_semiNl (pre := pre) (X := X) (by rw [h]; simp [resListText])).congr rfl
      (by simp [resListText]) rfl (by simp [resListToks])⟩
  | [R], h =>
    obtain ⟨r0, rr, hrl, hr1, hr2⟩ := sType_head R
    have h' : src.chars.toList = pre ++ ' ' :: '-' :: '>' :: ' ' :: (R.name.toList ++
        ';' :: '\n' :: X) := by rw [h]; simp [resListText, String.toList_append]
    have s1 := seg_space (src := src) (pre := pre) (d := '-') (post := '>' :: ' ' ::
      (R.name.toList ++ ';' :: '\n' :: X)) (by rw [h']; simp) (by decide) (by decide)
    have s2 := seg_fixed (src := src) (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (pre := pre ++ [' ']) (post := R.name.toList ++ ';' :: '\n' :: X) rfl (by decide)
      (by rw [h']; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
    have s3 := seg_space (src := src) (pre := pre ++ [' ', '-', '>']) (d := r0)
      (post := rr ++ ';' :: '\n' :: X) (by rw [h', hrl]; simp) hr1 hr2
    have s4 := seg_ident (src := src) (w := R.name) (c := ';') (pre := pre ++ [' ', '-', '>', ' '])
      (post := '\n' :: X) (sType_identOk R ';' (Or.inr (Or.inr rfl))) (by rw [h']; simp)
    have s5 := seg_semiNl (src := src) (pre := pre ++ [' ', '-', '>', ' '] ++ R.name.toList)
      (X := X) (by rw [h']; simp)
    have hRL : R.name.toList.length = R.name.length := String.length_toList
    simp only [List.length_append, List.length_cons, List.length_nil, hRL] at s1 s2 s3 s4 s5
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega))
      s4 (by omega)) s5 (by omega)).congr rfl ?_ rfl (by simp [resListToks])⟩
    have : (resListText [R]).length = R.name.length + 4 := by
      have e1 : (resListText [R]).length = (resListText [R]).toList.length :=
        String.length_toList.symm
      rw [e1]; simp [resListText, String.toList_append, hRL]
    omega
  | R :: S :: rest, h =>
    have h' : src.chars.toList = pre ++ ' ' :: '-' :: '>' :: ' ' :: '(' ::
        ((tyListText (R :: S :: rest)).toList ++ ')' :: ';' :: '\n' :: X) := by
      rw [h]; simp [resListText, String.toList_append]
    obtain ⟨c0, tl, hcl, hc⟩ := tyListText_head_if R (S :: rest)
    have s1 := seg_space (src := src) (pre := pre) (d := '-') (post := '>' :: ' ' :: '(' ::
      ((tyListText (R :: S :: rest)).toList ++ ')' :: ';' :: '\n' :: X)) (by rw [h']; simp)
      (by decide) (by decide)
    have s2 := seg_fixed (src := src) (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
      (c := ' ') (pre := pre ++ [' ']) (post := '(' :: ((tyListText (R :: S :: rest)).toList ++
        ')' :: ';' :: '\n' :: X)) rfl (by decide) (by rw [h']; simp) (by decide) (by decide)
      (by decide) (by decide) (by simp)
    have s3 := seg_space (src := src) (pre := pre ++ [' ', '-', '>']) (d := '(')
      (post := (tyListText (R :: S :: rest)).toList ++ ')' :: ';' :: '\n' :: X)
      (by rw [h']; simp) (by decide) (by decide)
    have s4 := seg_lparen' (src := src) (pre := pre ++ [' ', '-', '>', ' ']) (c := c0)
      (post := tl ++ ')' :: ';' :: '\n' :: X) (by rw [h', hcl]; simp) (Or.inr hc)
    obtain ⟨n5, s5⟩ := seg_tyList (src := src) (R :: S :: rest) (pre ++ [' ', '-', '>', ' ', '('])
      (';' :: '\n' :: X) (by rw [h']; simp)
    have s6 := seg_fixed (src := src) (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ';')
      (pre := pre ++ [' ', '-', '>', ' ', '('] ++ (tyListText (R :: S :: rest)).toList)
      (post := '\n' :: X) rfl (by decide) (by rw [h']; simp) (by decide) (by decide) (by decide)
      (by decide) (by simp)
    have s7 := seg_semiNl (src := src)
      (pre := pre ++ [' ', '-', '>', ' ', '('] ++ (tyListText (R :: S :: rest)).toList ++ [')'])
      (X := X) (by rw [h']; simp)
    have hLL : (tyListText (R :: S :: rest)).toList.length = (tyListText (R :: S :: rest)).length :=
      String.length_toList
    simp only [List.length_append, List.length_cons, List.length_nil, hLL] at s1 s2 s3 s4 s5 s6 s7
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2
      (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega)) s6 (by omega)) s7
      (by omega)).congr rfl ?_ rfl (by simp [resListToks])⟩
    have : (resListText (R :: S :: rest)).length = (tyListText (R :: S :: rest)).length + 6 := by
      have e1 : (resListText (R :: S :: rest)).length =
          (resListText (R :: S :: rest)).toList.length := String.length_toList.symm
      rw [e1]; simp [resListText, String.toList_append, hLL]
    omega

theorem resListText_head (rs : List SType) (X : List Char) :
    ∃ c tl, (resListText rs).toList ++ ';' :: X = c :: tl ∧ (c = ' ' ∨ c = ';') := by
  match rs with
  | [] => exact ⟨';', X, by simp [resListText], Or.inr rfl⟩
  | [R] => exact ⟨' ', '-' :: '>' :: ' ' :: (R.name.toList ++ ';' :: X),
      by simp [resListText, String.toList_append], Or.inl rfl⟩
  | R :: S :: rest => exact ⟨' ', '-' :: '>' :: ' ' :: '(' ::
      ((tyListText (R :: S :: rest)).toList ++ ')' :: ';' :: X),
      by simp [resListText, String.toList_append], Or.inl rfl⟩

/-- **The whole declaration line** is a context-free lexer segment. -/
theorem textSeg_typeDeclR (tn : String) (ps rs : List SType) (htn : IdentOk tn ' ' = true) :
    TextSeg (typeDeclRText tn ps rs) (typeDeclRToks tn ps rs) := by
  intro src pre X hX
  have hT : (typeDeclRText tn ps rs).toList =
      (headText tn ps).toList ++ (resListText rs).toList ++ [';', '\n'] := by
    simp [typeDeclRText, headText, String.toList_append]
  rw [hT] at hX
  obtain ⟨c, tl, hc, hc'⟩ := resListText_head rs ('\n' :: X)
  obtain ⟨n1, s1⟩ := seg_head (src := src) tn ps htn (pre := pre) (post := tl) hc'
    (by rw [hX, ← hc]; simp)
  obtain ⟨n2, s2⟩ := seg_resTail (src := src) rs (pre := pre ++ (headText tn ps).toList) (X := X)
    (by rw [hX]; simp)
  have hHL : (headText tn ps).toList.length = (headText tn ps).length := String.length_toList
  simp only [List.length_append, hHL] at s2
  refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl (by simp [typeDeclRToks, headToks])⟩
  have e2 := congrArg List.length hT
  simp only [String.length_toList, List.length_append, List.length_cons, List.length_nil] at e2
  omega

theorem render_typeDeclR (tn : String) (ps rs : List SType) :
    Render.field (typeDeclRTarget tn ps rs).desc = .ok (typeDeclRText tn ps rs) := by
  have hm : ∀ qs : List SType, (qs.map SType.full).mapM Render.valType = .ok (qs.map SType.name) := by
    intro qs; induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.map_cons, List.mapM_cons, valType_sType, ih]; rfl
  match rs with
  | [] =>
    simp only [typeDeclRTarget, Render.field, Render.subType, Render.funcType, funcTypeR,
      List.map_nil, List.isEmpty_nil]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_params _ (fun T => by simp [valType_sType])]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclRText, resListText, tyListText, String.toList_append, toString]
  | [R] =>
    simp only [typeDeclRTarget, Render.field, Render.subType, Render.funcType, funcTypeR,
      List.map_cons, List.map_nil, List.isEmpty_cons, Render.resultType, valType_sType]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_params _ (fun T => by simp [valType_sType])]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclRText, resListText, tyListText, String.toList_append, toString]
  | R :: S :: rest =>
    simp only [typeDeclRTarget, Render.field, Render.subType, Render.funcType, funcTypeR,
      List.map_cons, List.isEmpty_cons, Render.resultType]
    simp only [Option.isSome_none, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_params _ (fun T => by simp [valType_sType])]
    have := hm (R :: S :: rest)
    simp only [List.map_cons] at this
    simp only [this]
    apply congrArg Except.ok
    apply String.ext
    simp [typeDeclRText, resListText, tyListText, String.toList_append, toString]

theorem ascii_typeDeclR (tn : String) (ps rs : List SType) (htn : IdentOk tn ' ' = true) :
    ∀ c ∈ (typeDeclRText tn ps rs).toList, c.toNat < 128 := by
  have hr : ∀ c ∈ (resListText rs).toList, c.toNat < 128 := by
    match rs with
    | [] => simp [resListText]
    | [R] =>
      have hR : ∀ c ∈ R.name.toList, c.toNat < 128 := by cases R <;> decide
      exact asc_append (by decide) hR
    | R :: S :: rest =>
      exact asc_append (asc_append (by decide) (asc_tyList _)) (by decide)
  refine asc_append (asc_append (asc_append (asc_append (asc_append (asc_append ?_
    (identOk_ascii htn)) ?_) (asc_tyList ps)) ?_) hr) ?_ <;> decide

theorem fieldRT_typeDeclR (tn : String) (ps rs : List SType) (htn : IdentOk tn ' ' = true) :
    FieldRT (typeDeclRSeg tn ps rs) (typeDeclRText tn ps rs) :=
  ⟨render_typeDeclR tn ps rs, ascii_typeDeclR tn ps rs htn, textSeg_typeDeclR tn ps rs htn,
    typeDeclRSeg_ok tn ps rs⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnRoundTrip in
theorem parseString_render_mixedDeclR (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, ((MixedFnRT p ∨ p = (Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Seg,
        Silmaril.Wasm.Wax.Full.Decompile.Param.TypeRoundTrip.typeI32Text)) ∨
      ∃ tn ps R, IdentOk tn ' ' = true ∧ p = (typeDeclSeg tn ps R, typeDeclText tn ps R)) ∨
      ∃ tn ps rs, IdentOk tn ' ' = true ∧ p = (typeDeclRSeg tn ps rs, typeDeclRText tn ps rs)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine FieldRoundTrip.parseString_render_fields rts (fun p hp => ?_)
  rcases h p hp with hold | ⟨tn, ps, rs, htn, rfl⟩
  · rcases hold with (hm | rfl) | ⟨tn, ps, R, htn, rfl⟩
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
  · exact fieldRT_typeDeclR tn ps rs htn

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
