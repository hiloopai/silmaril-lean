module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundBlkParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExportGlobalRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncTypeParamsRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteSourceLex
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StmtRun
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import all Init.Data.Range.Basic

@[expose] public section

/-! # Proofs: function fields with a statement-list body round-trip -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse (StmtSeq)
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ManyParse (attrKinds exportAttr)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse
  (sty sty_name sty_full twoParams hdTailT frun_funDecl_namedT reloc_ft)

/-! ## The body's statement run, as a `BlkSeq` -/

theorem fbKinds_nil (s : BodyStmt) : fbKinds s [] = s.kinds ++ [.semi] := by
  simp [fbKinds, stmtsKinds, BodyStmt.lex]

theorem fbKinds_cons (s s' : BodyStmt) (ss : List BodyStmt) :
    fbKinds s (s' :: ss) = s.kinds ++ .semi :: fbKinds s' ss := by
  simp [fbKinds, stmtsKinds, BodyStmt.lex]

theorem fuel_le_fbFuel (s : BodyStmt) (ss : List BodyStmt) : s.fuel ≤ fbFuel s ss := by
  simp [fbFuel]

theorem fbFuel_cons (s s' : BodyStmt) (ss : List BodyStmt) :
    fbFuel s (s' :: ss) = s.fuel + fbFuel s' ss := by
  simp [fbFuel]

/-- **The statement run**, at any statement fuel at least the body's total fuel. -/
theorem blkSeq_fb {ts : Array LToken} {n : Nat} :
    ∀ (ss : List BodyStmt) (s : BodyStmt) (j : Nat) (r : List Token),
      (∀ x ∈ s :: ss, StmtCursor x) → fbFuel s ss ≤ n →
      (KL ts).drop j = fbKinds s ss ++ r →
      ∃ ys bs, StmtBlockParse.BlkSeq ts n j ys bs (j + (fbKinds s ss).length) ∧
        ys.map (relocInstr Loc.dummy) = fbWax s ss
  | [], s, j, r, hc, hn, h => by
    rw [fbKinds_nil] at h ⊢
    have h' : (KL ts).drop j = s.kinds ++ .semi :: r := by rw [h]; simp
    obtain ⟨y, b, hb, hy⟩ := hc s (by simp) ts n j (j + s.kinds.length + 1) r [] []
      (by simpa [fbFuel] using hn) h' (StmtBlockParse.BlkSeq.nil _)
    exact ⟨[y], [b], by simpa [Nat.add_assoc] using hb, by simp [hy, fbWax]⟩
  | s' :: ss, s, j, r, hc, hn, h => by
    rw [fbKinds_cons] at h ⊢
    have h' : (KL ts).drop j = s.kinds ++ .semi :: (fbKinds s' ss ++ r) := by rw [h]; simp
    have hj : (KL ts).drop (j + s.kinds.length + 1) = fbKinds s' ss ++ r :=
      fdrop_succ (fdrop_add h')
    rw [fbFuel_cons] at hn
    obtain ⟨ys, bs, hb, hw⟩ := blkSeq_fb (n := n) ss s' _ r (fun x hx => hc x (by simp_all))
      (by omega) hj
    obtain ⟨y, b, hb', hy⟩ := hc s (by simp) ts n j _ (fbKinds s' ss ++ r) ys bs (by omega)
      h' hb
    refine ⟨y :: ys, b :: bs, ?_, ?_⟩
    · have e : j + (s.kinds ++ Token.semi :: fbKinds s' ss).length =
          j + s.kinds.length + 1 + (fbKinds s' ss).length := by simp; omega
      rw [e]; exact hb'
    · simp only [List.map_cons, hy, hw, fbWax]

/-! ## The function field's `moduleField` read -/

theorem fnHeadToks_eq (f tn : String) (t : IntType) :
    fnHeadToks f tn t = .ident f :: (hdTailT tn (sty t) ++ [.lbrace]) := by
  have h0 := Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_zero
  have h1 := Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_one
  simp [fnHeadToks, hdTailT, paramsToks, twoParams, SParam.toks, resToks, sty_name, h0, h1]

/-- A function field with no attributes and a `stmtList` body. -/
theorem frun_moduleField_fnPlain {ts : Array LToken} {i n j : Nat}
    {f tn : String} {T : SType} {es : List (Instr Loc)} {r₀ r : List Token}
    (h : (KL ts).drop i = .fn :: .ident f :: (hdTailT tn T ++ .lbrace :: r₀))
    (hsl : frun (stmtList ts (n + 1)) (i + 16) = .ok (es, j))
    (hr : (KL ts).drop j = .rbrace :: r) :
    ∃ l₁ l₂ ft sp, frun (moduleField ts (n + 3)) i =
        .ok (.plain ⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, es) [], sp⟩, j + 1) ∧
      ft.params.map pview = (twoParams T).map SParam.view ∧ ft.results = [T.full] := by
  have h0 : (KL ts).drop i = .fn :: .ident f :: .colon :: (.ident tn :: .lparen ::
      (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace :: r₀))) := by
    rw [h]; simp [hdTailT]
  obtain ⟨s, hs0⟩ := frun_startPos ts i
  obtain ⟨lt2, hpk2, htok2⟩ := frun_tokAt (k := 2) h0 rfl
  have h1 : (KL ts).drop (i + 1) = .ident f :: .colon :: .ident tn ::
      (.lparen :: (paramsToks (twoParams T) ++ .rparen :: (resToks (some T) ++ .lbrace :: r₀))) :=
    fdrop_succ h0
  obtain ⟨ds, hds⟩ := frun_startPos ts i
  obtain ⟨l₁, l₂, ft, hfd, hp, hrr⟩ := frun_funDecl_namedT (s := ds) h1
  have hb : (KL ts).drop (i + 1 + 3 + 11) = .lbrace :: r₀ := by
    have := fdrop_add (l := .ident f :: hdTailT tn T) (r := .lbrace :: r₀)
      (by rw [h1]; simp [hdTailT])
    rw [← this]; congr 1
  obtain ⟨sp, hdef⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.frun_definition_list
    (n := n) (s := s) (attrs := []) h hds hfd hb (by simpa using hsl) hr
  refine ⟨l₁, l₂, ft, sp, ?_, hp, hrr⟩
  have hal : frun (attrList ts (n + 1 + 1)) i = .ok ([], i) := frun_attrList_none h (by simp)
  have hdef' : frun (definition ts (n + 2) s []) i = _ := hdef
  simp only [moduleField, frun_bind, hs0, frun_peek h0, frun_peek2 h0, hpk2, hal, hdef',
    frun_pure]

theorem reloc_exportAttr (name : String) (l₁ l₂ : Loc) :
    relocAttribute Loc.dummy (exportAttr name.toUTF8.toList l₁ l₂) =
      Convert.stringAttr "export" name := by
  simp [relocAttribute, exportAttr, Convert.stringAttr, Convert.mk, Instr.noLoc, Instr.ofDesc,
    relocOptInstr, relocInstr, relocDesc, mkI, relocHints]
  rfl

theorem reloc_fn {exp : Option String} {f tn : String} {t : IntType} {l₁ l₂ sp : Loc}
    {ft : Silmaril.Wasm.Wax.Full.FuncType} {es : List (Instr Loc)} {as : List Attribute}
    (hp : ft.params.map pview = (twoParams (sty t)).map SParam.view)
    (hrr : ft.results = [(sty t).full])
    (ha : as.map (relocAttribute Loc.dummy) = expAttrs exp) :
    relocLocatedField Loc.dummy ⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, es) as, sp⟩ =
      fnTarget exp f tn t (es.map (relocInstr Loc.dummy)) := by
  have h0 := Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_zero
  have h1 := Proofs.Wasm.Wax.Full.LexInt.OpTreeModule.localName_one
  simp only [relocLocatedField, relocField, Option.map_some, reloc_ft hp hrr, ha,
    Proofs.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.relocInstrs_eq_map, fnTarget, h0, h1,
    sty_full]
  rfl

/-! ## The function field's cursor -/

theorem stmtList_body {ts : Array LToken} {n j : Nat} {s : BodyStmt} {ss : List BodyStmt}
    {r : List Token} (hc : ∀ x ∈ s :: ss, StmtCursor x) (hn : fbFuel s ss ≤ n)
    (h : (KL ts).drop j = fbKinds s ss ++ .rbrace :: r) :
    ∃ ys, frun (stmtList ts (n + 1)) j = .ok (ys, j + (fbKinds s ss).length) ∧
      ys.map (relocInstr Loc.dummy) = fbWax s ss ∧
      (KL ts).drop (j + (fbKinds s ss).length) = .rbrace :: r := by
  obtain ⟨ys, bs, hb, hw⟩ := blkSeq_fb ss s j _ hc hn h
  have hr := fdrop_add h
  exact ⟨ys, StmtBlockParse.stmtList_blk hb hr, hw, hr⟩

theorem fieldCursor_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hc : ∀ x ∈ s :: ss, StmtCursor x) :
    FieldCursor (fnToks exp f tn t s ss) (fbFuel s ss + 5)
      (fnTarget exp f tn t (fbWax s ss)) := by
  intro ts i k r h
  cases exp with
  | none =>
    have h' : (KL ts).drop i = .fn :: .ident f :: (hdTailT tn (sty t) ++ .lbrace ::
        (fbKinds s ss ++ .rbrace :: r)) := by
      rw [h]; simp [fnToks, expToks, fnHeadToks_eq]
    have hB : (KL ts).drop (i + 16) = fbKinds s ss ++ .rbrace :: r := by
      have := fdrop_add (l := .fn :: .ident f :: (hdTailT tn (sty t) ++ [.lbrace]))
        (r := fbKinds s ss ++ .rbrace :: r) (by rw [h']; simp)
      simpa [hdTailT, paramsToks, twoParams, SParam.toks, resToks] using this
    obtain ⟨ys, hsl, hw, hr⟩ := stmtList_body (n := k + fbFuel s ss + 2) hc (by omega) hB
    obtain ⟨l₁, l₂, ft, sp, hmf, hp, hrr⟩ := frun_moduleField_fnPlain (n := k + fbFuel s ss + 2)
      h' (by simpa using hsl) hr
    refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, ys) [], sp⟩, ?_, ?_⟩
    · rw [show k + (fbFuel s ss + 5) = k + fbFuel s ss + 2 + 3 by omega, hmf]
      congr 2
      simp [fnToks, expToks, fnHeadToks]; omega
    · rw [reloc_fn (exp := none) hp hrr (by simp [expAttrs]), hw]
  | some name =>
    have h' : (KL ts).drop i = attrKinds name.toUTF8.toList ++ .fn :: .ident f ::
        (hdTailT tn (sty t) ++ .lbrace :: (fbKinds s ss ++ .rbrace :: r)) := by
      rw [h]; simp [fnToks, expToks, ExportGlobalParse.exportToks, attrKinds, fnHeadToks_eq]
    have hB : (KL ts).drop (i + 22) = fbKinds s ss ++ .rbrace :: r := by
      have := fdrop_add (l := attrKinds name.toUTF8.toList ++ .fn :: .ident f ::
        (hdTailT tn (sty t) ++ [.lbrace])) (r := fbKinds s ss ++ .rbrace :: r) (by rw [h']; simp)
      simpa [attrKinds, hdTailT, paramsToks, twoParams, SParam.toks, resToks] using this
    obtain ⟨ys, hsl, hw, hr⟩ := stmtList_body (n := k + fbFuel s ss + 2) hc (by omega) hB
    obtain ⟨lf, hmf, l₁, l₂, l₃, l₄, ft, sp, rfl, hp, hrr⟩ :=
      Proofs.Wasm.Wax.Full.Decompile.Param.BoundBlkParse.frun_moduleField_boundT_list
        (n := k + fbFuel s ss) h' (by simpa using hsl) hr
    refine ⟨⟨.func ⟨f, l₁⟩ (some ⟨tn, l₂⟩) (some ft) (none, ys)
      [exportAttr name.toUTF8.toList l₃ l₄], sp⟩, ?_, ?_⟩
    · rw [show k + (fbFuel s ss + 5) = k + fbFuel s ss + 5 by omega, hmf]
      congr 2
      simp [fnToks, expToks, ExportGlobalParse.exportToks, fnHeadToks]; omega
    · rw [reloc_fn (exp := some name) hp hrr
        (by simp only [expAttrs, List.map_cons, List.map_nil, reloc_exportAttr]), hw]

/-! ## The function field's lexer segment -/

open Silmaril.Wasm.Wax.Full.Lex Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_space) in
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsParse in
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip in
/-- **The header** `fn f: tn(x_0: T, x_1: T) -> T {`, before a newline. -/
theorem seg_fnHead {src : LexSource} (f tn : String) (t : IntType) (hf : IdentOk f ':' = true)
    (htn : IdentOk tn '(' = true) {pre X : List Char}
    (hX : src.chars.toList = pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++
      ['('] ++ (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList ++
      [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) :
    ∃ n, RunSeg src pre.length (pre.length + (3 + f.length + 2 + tn.length + 1 +
      (pListText [(some "x_0", sty t), (some "x_1", sty t)]).length + 5 + (tyName t).length + 2))
      n (.fn :: fnHeadToks f tn t) := by
  obtain ⟨f0, fr, hfl, hf1, hf2⟩ := identOk_head hf
  obtain ⟨n0, nr, hnl, hn1, hn2⟩ := identOk_head htn
  generalize hPL : (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList = PL at hX
  have hPLe : PL = (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList := hPL.symm
  obtain ⟨y0, yr, hyl⟩ : ∃ y0 yr, (tyName t).toList = y0 :: yr ∧ y0 = 'i' := by
    cases t
    · exact ⟨'i', _, rfl, rfl⟩
    · exact ⟨'i', _, rfl, rfl⟩
  have hnm : NamesOk [(some "x_0", sty t), (some "x_1", sty t)] := by
    intro p hp x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Option.some.injEq] at hx <;> subst hx <;> decide
  have hty : IdentOk (tyName t) ' ' = true := by cases t <;> decide
  have s1 := seg_kw (src := src) (kw := "fn") (k := .fn) (pre := pre)
    (post := f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++
      (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) (Or.inl ⟨rfl, rfl⟩) (by rw [hX]; simp)
  have s2 := seg_space (src := src) (pre := pre ++ ['f', 'n']) (d := f0)
    (post := fr ++ [':', ' '] ++ tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++
      (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) (by rw [hX, hfl]; simp) hf1 hf2
  have s3 := seg_ident (src := src) (w := f) (c := ':') (pre := pre ++ ['f', 'n', ' '])
    (post := ' ' :: (tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++
      (tyName t).toList ++ [' ', '{'] ++ '\n' :: X)) hf (by rw [hX]; simp)
  have s4 := seg_fixed (src := src) (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
    (pre := pre ++ ['f', 'n', ' '] ++ f.toList)
    (post := tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++
      (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) rfl (by decide) (by rw [hX]; simp)
    (by decide) (by decide) (by decide) (by decide) (by simp)
  have s5 := seg_space (src := src) (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':'])
    (d := n0) (post := nr ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++
      (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) (by rw [hX, hnl]; simp) hn1 hn2
  have s6 := seg_ident (src := src) (w := tn) (c := '(')
    (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '])
    (post := PL ++ [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++ '\n' :: X)
    htn (by rw [hX]; simp)
  obtain ⟨cx, tlx, hcx, hcx'⟩ :=
    Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.after_lparenP
    [(some "x_0", sty t), (some "x_1", sty t)] hnm
    ([' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++ '\n' :: X)
  rw [← hPLe] at hcx
  have s7 := Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.seg_lparen_any
    (src := src) (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList)
    (c := cx) (post := tlx) (by rw [hX, ← hcx]; simp) hcx'
  obtain ⟨n8, s8⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.seg_pList
    (src := src) [(some "x_0", sty t), (some "x_1", sty t)]
    (pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('])
    ([' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) hnm
    (by rw [hX, ← hPLe]; simp)
  have s9 := seg_fixed (src := src) (s := ")") (t := .rparen) (c0 := ')') (rest := []) (c := ' ')
    (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++ PL)
    (post := '-' :: '>' :: ' ' :: ((tyName t).toList ++ [' ', '{'] ++ '\n' :: X)) rfl
    (by decide) (by rw [hX]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s10 := seg_space (src := src)
    (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++ PL ++ [')'])
    (d := '-') (post := '>' :: ' ' :: ((tyName t).toList ++ [' ', '{'] ++ '\n' :: X))
    (by rw [hX]; simp) (by decide) (by decide)
  have s11 := seg_fixed (src := src) (s := "->") (t := .arrow) (c0 := '-') (rest := ['>'])
    (c := ' ') (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++
      PL ++ [')', ' ']) (post := (tyName t).toList ++ [' ', '{'] ++ '\n' :: X) rfl (by decide)
    (by rw [hX]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
  have s12 := seg_space (src := src) (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++
      tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>']) (d := y0)
    (post := yr ++ [' ', '{'] ++ '\n' :: X) (by rw [hX, hyl.1]; simp)
    (by rw [hyl.2]; decide) (by rw [hyl.2]; decide)
  have s13 := seg_ident (src := src) (w := tyName t) (c := ' ') (pre := pre ++ ['f', 'n', ' '] ++
      f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '])
    (post := '{' :: '\n' :: X) hty (by rw [hX]; simp)
  have s14 := seg_space (src := src) (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++
      tn.toList ++ ['('] ++ PL ++ [')', ' ', '-', '>', ' '] ++ (tyName t).toList) (d := '{')
    (post := '\n' :: X) (by rw [hX]; simp) (by decide) (by decide)
  have s15 := seg_fixed (src := src) (s := "{") (t := .lbrace) (c0 := '{') (rest := [])
    (c := '\n') (pre := pre ++ ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++
      PL ++ [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ']) (post := X) rfl (by decide)
    (by rw [hX]; simp) (by decide) (by decide) (by decide) (by decide) (by simp)
  have hfL : f.toList.length = f.length := String.length_toList
  have hnL : tn.toList.length = tn.length := String.length_toList
  have hyL : (tyName t).toList.length = (tyName t).length := String.length_toList
  have hPLL : PL.length = (pListText [(some "x_0", sty t), (some "x_1", sty t)]).length := by
    rw [hPLe]; exact String.length_toList
  have hfr : f.length = fr.length + 1 := by rw [← hfL, hfl]; simp
  have hnr : tn.length = nr.length + 1 := by rw [← hnL, hnl]; simp
  have hyr : (tyName t).length = yr.length + 1 := by rw [← hyL, hyl.1]; simp
  simp only [List.length_append, List.length_cons, List.length_nil, hfL, hnL, hyL, hPLL,
    show "fn".length = 2 from rfl] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
    s1 s2 (by omega)) s3 (by omega)) s4 (by omega)) s5 (by omega)) s6 (by omega)) s7 (by omega))
    s8 (by omega)) s9 (by omega)) s10 (by omega)) s11 (by omega)) s12 (by omega)) s13 (by omega))
    s14 (by omega)) s15 (by omega)).congr rfl (by omega) rfl ?_⟩
  simp [fnHeadToks, pListToks, pItemToks, sty_name]

open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip in
theorem pList_two (t : IntType) :
    pListText [(some "x_0", sty t), (some "x_1", sty t)] =
      "x_0: " ++ tyName t ++ ", x_1: " ++ tyName t := by
  apply String.ext
  rw [Proofs.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip.pListText_cons_cons]
  simp [pListText, pItemText, sty_name, String.toList_append]

open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip in
/-- The function text, as characters. -/
theorem fnText_toList (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) :
    (fnText exp f tn t s ss).toList = (expText exp).toList ++ (['f', 'n', ' '] ++ f.toList ++
      [':', ' '] ++ tn.toList ++ ['('] ++
      (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList ++
      [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++
      '\n' :: (List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList)) := by
  rw [pList_two]
  simp [fnText, String.toList_append, List.replicate]

open Silmaril.Wasm.Wax.Full.Lex Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps in
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeParamsRoundTrip in
/-- **The field after its attribute**: header, body run and closing brace. -/
theorem seg_fnRest {src : LexSource} (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtLex x.lex) {pre X : List Char}
    (hX : src.chars.toList = pre ++ (['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++
      ['('] ++ (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList ++
      [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++
      '\n' :: (List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList)) ++ X) :
    ∃ n, RunSeg src pre.length (pre.length + (['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++
      tn.toList ++ ['('] ++ (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList ++
      [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] ++
      '\n' :: (List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList)).length) n
      (.fn :: fnHeadToks f tn t ++ fbKinds s ss ++ [.rbrace]) := by
  have hs0 : StmtLex s.lex := hs s (by simp)
  have hss : ∀ e ∈ ss.map BodyStmt.lex, StmtLex e := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hs x (by simp [hx])
  generalize hH : ['f', 'n', ' '] ++ f.toList ++ [':', ' '] ++ tn.toList ++ ['('] ++
    (pListText [(some "x_0", sty t), (some "x_1", sty t)]).toList ++
    [')', ' ', '-', '>', ' '] ++ (tyName t).toList ++ [' ', '{'] = H at hX ⊢
  obtain ⟨n1, s1⟩ := seg_fnHead (src := src) f tn t hf htn (pre := pre)
    (X := List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList ++ X) (by rw [hX, ← hH]; simp)
  have hHL : H.length = 3 + f.length + 2 + tn.length + 1 +
      (pListText [(some "x_0", sty t), (some "x_1", sty t)]).length + 5 +
      (tyName t).length + 2 := by
    rw [← hH]; simp [String.length_toList]; omega
  rw [← hHL] at s1
  have s2 := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex.seg_nl (src := src) (pre := pre ++ H)
    (post := List.replicate 4 ' ' ++ fbLit s ss ++ ";\n}\n".toList ++ X) (by rw [hX]; simp)
  obtain ⟨x0, xr, hxl, hx1, hx2⟩ :=
    Proofs.Wasm.Wax.Full.LexInt.StmtRun.stmtsLit_head s.lex (ss.map BodyStmt.lex) hs0
  have s3 := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex.seg_ws (src := src)
    (pre := pre ++ H ++ ['\n']) (d := x0) (post := xr ++ ";\n}\n".toList ++ X) 4 (by decide)
    (by rw [hX, show fbLit s ss = x0 :: xr from hxl]; simp) hx1 hx2
  obtain ⟨n4, s4⟩ := Proofs.Wasm.Wax.Full.LexInt.StmtRun.seg_stmts (src := src) s.lex
    (ss.map BodyStmt.lex) hs0 hss (pre := pre ++ H ++ ['\n'] ++ List.replicate 4 ' ')
    (post := "\n}\n".toList ++ X) (by rw [hX]; simp [fbLit])
  have s5 := Proofs.Wasm.Wax.Full.LexInt.ManyConst.seg_D (src := src)
    (pre := pre ++ H ++ ['\n'] ++ List.replicate 4 ' ' ++ fbLit s ss) (X := X)
    (by rw [hX]; simp [Proofs.Wasm.Wax.Full.LexInt.ManyConst.FD])
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    at s1 s2 s3 s4 s5
  have hFL : (fbLit s ss).length = (stmtsLit s.lex (ss.map BodyStmt.lex)).length := rfl
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by omega)) s3 (by omega))
    s4 (by omega)) s5 (by omega)).congr rfl ?_ rfl ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_replicate, hFL]
    simp; omega
  · simp [fbKinds]

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
/-- **The rendered function field is a context-free lexer segment.** -/
theorem textSeg_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtLex x.lex) :
    TextSeg (fnText exp f tn t s ss) (fnToks exp f tn t s ss) := by
  intro src pre X hX
  rw [fnText_toList] at hX
  have hlen : (fnText exp f tn t s ss).length = (fnText exp f tn t s ss).toList.length :=
    String.length_toList.symm
  rw [hlen, fnText_toList]
  cases exp with
  | none =>
    obtain ⟨n, sg⟩ := seg_fnRest (src := src) f tn t s ss hf htn hs (pre := pre) (X := X)
      (by rw [hX]; simp [expText])
    exact ⟨n, sg.congr rfl (by simp [expText]) rfl (by simp [fnToks, expToks])⟩
  | some name =>
    obtain ⟨n1, s1⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.seg_exportLine
      (src := src) name (pre := pre) (by rw [hX]; simp [expText]; rfl)
    obtain ⟨n2, s2⟩ := seg_fnRest (src := src) f tn t s ss hf htn hs
      (pre := pre ++ (ExportGlobalRoundTrip.exportText name).toList) (X := X)
      (by rw [hX]; simp [expText])
    have hEL : (ExportGlobalRoundTrip.exportText name).toList.length =
        (ExportGlobalRoundTrip.exportText name).length := String.length_toList
    simp only [List.length_append, hEL] at s2
    refine ⟨_, (RunSeg.seq s1 s2 rfl).congr rfl ?_ rfl ?_⟩
    · simp [expText, hEL]; omega
    · simp [fnToks, expToks]

/-! ## Render -/

theorem stmts_cons {n : Nat} {w : Instr Loc} {ws : List (Instr Loc)} {a b : String}
    (h1 : Render.stmts n [w] = .ok a) (h2 : Render.stmts n ws = .ok b) :
    Render.stmts n (w :: ws) = .ok (a ++ b) := by
  cases he : Render.expr n Render.pStmt w with
  | error e => simp [Render.stmts, he, bind, Except.bind] at h1
  | ok x =>
    simp only [Render.stmts, he, h2, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h1 ⊢
    rw [← h1]
    apply String.ext
    simp [String.toList_append]

/-- **The body's statements render as the run.** -/
theorem stmts_fb : ∀ (ss : List BodyStmt) (s : BodyStmt),
    (∀ x ∈ s :: ss, Render.stmts 1 [x.wax] = .ok ("    " ++ String.ofList x.text ++ ";\n")) →
    Render.stmts 1 (fbWax s ss) = .ok ("    " ++ String.ofList (fbLit s ss) ++ ";\n")
  | [], s, h => by
    have := h s (by simp)
    simpa [fbWax, fbLit, stmtsLit, BodyStmt.lex] using this
  | s' :: ss, s, h => by
    have h1 := h s (by simp)
    have h2 := stmts_fb ss s' (fun x hx => h x (by simp_all))
    rw [show fbWax s (s' :: ss) = s.wax :: fbWax s' ss from rfl, stmts_cons h1 h2]
    apply congrArg Except.ok
    apply String.ext
    simp [fbLit, stmtsLit, BodyStmt.lex, String.toList_append]

theorem attributes_exp (exp : Option String) :
    Render.attributes (expAttrs exp) = .ok (expText exp) := by
  cases exp with
  | none => simp [expAttrs, expText, Render.attributes, bind, Except.bind, pure, Except.pure]
  | some name =>
    have ha : Render.attr (Convert.stringAttr "export" name) =
        .ok ("#[export = " ++ Render.stringLit name.toUTF8.toList ++ "]") := by
      simp [Render.attr, Convert.stringAttr, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.expr,
        Render.desc, toString]
      rfl
    simp only [expAttrs, Render.attributes, List.mapM_cons, List.mapM_nil, ha, bind,
      Except.bind, pure, Except.pure, expText, ExportGlobalRoundTrip.exportText]
    apply congrArg Except.ok
    apply String.ext
    simp [String.toList_append]

/-- **Production `Render.field` prints the function field as `fnText`.** -/
theorem render_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt)
    (h : ∀ x ∈ s :: ss, Render.stmts 1 [x.wax] = .ok ("    " ++ String.ofList x.text ++ ";\n")) :
    Render.field (fnTarget exp f tn t (fbWax s ss)).desc = .ok (fnText exp f tn t s ss) := by
  have hs := stmts_fb ss s h
  have hne : ("    " ++ String.ofList (fbLit s ss) ++ ";\n") ≠ "" := by
    rw [ne_eq, ← String.toList_inj]; simp
  have hat := attributes_exp exp
  cases t <;>
  · simp only [fnTarget, Render.field, Convert.L, Located.noLoc, Convert.ident, hat,
      Render.funcType, Render.valType, Render.braced, hs, Convert.numType, Render.resultType,
      List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure, Option.map_some,
      Option.getD_some, Option.map_none, Option.getD_none, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte]
    simp only [hne, String.isEmpty_iff, ↓reduceIte]
    apply congrArg Except.ok
    apply String.ext
    simp [fnText, Render.indent, String.toList_append, toString, tyName]

/-! ## ASCII, the size bound, and the field contract -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
theorem ascii_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtLex x.lex) :
    ∀ c ∈ (fnText exp f tn t s ss).toList, c.toNat < 128 := by
  have hE : ∀ c ∈ (expText exp).toList, c.toNat < 128 := by
    cases exp with
    | none => simp [expText]
    | some name =>
      exact asc_append (asc_append (by decide) (StringLit.stringLit_ascii _)) (by decide)
  have hT : ∀ c ∈ (tyName t).toList, c.toNat < 128 := by cases t <;> decide
  have hL : ∀ c ∈ fbLit s ss, c.toNat < 128 :=
    Proofs.Wasm.Wax.Full.LexInt.StmtRun.stmtsLit_ascii s.lex (ss.map BodyStmt.lex) (hs s (by simp))
      (fun e he => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        exact hs x (by simp [hx]))
  have hF := identOk_ascii hf
  have hN := identOk_ascii htn
  intro c hc
  simp only [fnText, String.toList_append, String.toList_ofList, List.mem_append] at hc
  rcases hc with ((((((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc)
    | hc) | hc
  all_goals first
    | exact hE c hc | exact hF c hc | exact hN c hc | exact hT c hc | exact hL c hc
    | (revert c; decide)

theorem fbFuel_le : ∀ (ss : List BodyStmt) (s : BodyStmt),
    (∀ x ∈ s :: ss, x.fuel ≤ 64 * (x.kinds.length + 1)) → fbFuel s ss ≤ 64 * (fbKinds s ss).length
  | [], s, h => by
    have := h s (by simp)
    simp only [fbFuel, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fbKinds_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | s' :: ss, s, h => by
    have h1 := h s (by simp)
    have h2 := fbFuel_le ss s' (fun x hx => h x (by simp_all))
    rw [fbFuel_cons, fbKinds_cons]
    simp only [List.length_append, List.length_cons]
    omega

theorem fnSeg_ok (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hs : ∀ x ∈ s :: ss, StmtRT x) : (fnSeg exp f tn t s ss).Ok := by
  have hb := fbFuel_le ss s (fun x hx => (hs x hx).2.2.1)
  refine ⟨?_, ?_, fieldCursor_fn exp f tn t s ss (fun x hx => (hs x hx).2.2.2)⟩
  · cases exp with
    | none => exact ⟨.fn, _, rfl, by decide, by decide⟩
    | some name => exact ⟨.sharp, _, rfl, by decide, by decide⟩
  · simp only [fnSeg, fnToks, List.length_append, List.length_cons, fnHeadToks, List.length_nil]
    omega

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
/-- **The round-trip contract of the function field.** -/
theorem fieldRT_fn (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) (hf : IdentOk f ':' = true) (htn : IdentOk tn '(' = true)
    (hs : ∀ x ∈ s :: ss, StmtRT x) :
    FieldRT (fnSeg exp f tn t s ss) (fnText exp f tn t s ss) :=
  ⟨render_fn exp f tn t s ss (fun x hx => (hs x hx).1),
    ascii_fn exp f tn t s ss hf htn (fun x hx => (hs x hx).2.1),
    textSeg_fn exp f tn t s ss hf htn (fun x hx => (hs x hx).2.1), fnSeg_ok exp f tn t s ss hs⟩

/-! ## The two statement families -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockParse in
theorem stmtCursor_b (t : IntType) (e : BTree) : StmtCursor (bStmt t e) := by
  intro ts n j k r es bs hn h htail
  simp only [bStmt] at hn h htail ⊢
  by_cases hb' : e.isBlk = true
  · obtain ⟨c, rfl⟩ : ∃ c, e = .blk c := by
      cases e with
      | blk c => exact ⟨c, rfl⟩
      | _ => simp [BTree.isBlk] at hb'
    have hsk : (BTree.blk c).stmtKinds t = (BTree.blk c).kinds t 0 := rfl
    rw [hsk] at h htail
    have hcs : c.size + 1 = (BTree.blk c).size := rfl
    obtain ⟨x, hx, hxw⟩ := (frun_b t (ts := ts) c.size).2 c (le_refl _)
      (n - 64 * c.size - 16) j _ h
    have hdo : (KL ts).drop j = .do_ :: (([Token.ident (tyName t), .lbrace] ++
        c.stmtKinds t ++ [.semi, .rbrace]) ++ .semi :: r) := by
      rw [h]; simp [BTree.kinds, BTree.stmtKinds]
    have hq : (KL ts).drop (j + ((BTree.blk c).kinds t 0).length) = .semi :: r := fdrop_add h
    exact ⟨x, true, StmtBlockParse.BlkSeq.blockSemi hdo rfl (by simp [BTree.kinds])
      (by rwa [show n - 64 * c.size - 16 + 64 * c.size + 16 = n by omega] at hx) hq htail, hxw⟩
  · have hnb : e.isBlk = false := by simpa using hb'
    obtain ⟨x, hst, hxw⟩ := stmt_seq t (N := n - 4) hnb h (fun c u r' j' hj hu => by
      obtain ⟨x, k', hx, hxw, hxk⟩ := (frun_b t (ts := ts) e.size).1 e (le_refl _)
        (n - 4 - 64 * e.size + c) 0 u r' j' hj hu
      exact ⟨x, k', by rwa [show n - 4 - 64 * e.size + c + 64 * e.size = n - 4 + c by omega] at hx,
        hxw, hxk⟩)
    obtain ⟨t0, r0, q, hd0, hh, hiq, hstq, ⟨r', hq⟩, hnil⟩ := hst
    rw [show n - 4 + 4 = n by omega] at hstq
    have htail' : StmtBlockParse.BlkSeq ts n (q + 1) es bs k := by
      have e1 : q + 1 = j + (e.stmtKinds t).length + 1 := hnil.symm
      rw [e1]; exact htail
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt hd0 hh hiq hstq hq htail', hxw⟩

theorem stmts_b (t : IntType) (e : BTree) :
    Render.stmts 1 [e.wax t] = .ok ("    " ++ String.ofList (e.stmtText t 1) ++ ";\n") := by
  simp only [Render.stmts, Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.render_b t e 1 Render.pStmt,
    Proofs.Wasm.Wax.Full.Decompile.Param.EBlockP.startsWithBlock_wax t e, bind, Except.bind, pure,
    Except.pure, Except.ok.injEq]
  rw [← String.toList_inj]
  unfold BTree.stmtText
  split <;> simp_all [Render.indent, Render.pStmt, toString, String.toList_append]

/-- **A `BTree` expression statement** satisfies the statement contract, for every tree. -/
theorem stmtRT_b (t : IntType) (e : BTree) : StmtRT (bStmt t e) := by
  refine ⟨stmts_b t e, Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.stmtLex_b t e, ?_,
    stmtCursor_b t e⟩
  have := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.size_le_stmtKinds t e
  simp only [bStmt]
  omega

theorem stmtCursor_i (c a b : BTree) : StmtCursor (iStmt c a b) := by
  intro ts n j k r es bs hn h htail
  simp only [iStmt] at hn h htail ⊢
  have h' : (KL ts).drop j = [Token.if_] ++ c.kinds .i32 2 ++
      [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++ a.stmtKinds .i32 ++
      [Token.semi, Token.rbrace, Token.else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, Token.rbrace] ++ (.semi :: r) := by
    rw [h]; simp [iStmtKinds]
  obtain ⟨x, hx, hxw⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.IteTopParse.blockInstr_ite c a b
    (n - 64 * (c.size + a.size + b.size) - 23) j _ h'
  rw [show n - 64 * (c.size + a.size + b.size) - 23 + 64 * (c.size + a.size + b.size) + 23 = n
    by omega] at hx
  have hq : (KL ts).drop (j + (iStmtKinds c a b).length) = .semi :: r := fdrop_add h
  have hlen : ([Token.if_] ++ c.kinds .i32 2 ++
      [Token.fatarrow, Token.ident (tyName .i32), Token.lbrace] ++ a.stmtKinds .i32 ++
      [Token.semi, Token.rbrace, Token.else_, Token.lbrace] ++ b.stmtKinds .i32 ++
      [Token.semi, Token.rbrace]).length = (iStmtKinds c a b).length := rfl
  rw [hlen] at hx
  exact ⟨x, true, StmtBlockParse.BlkSeq.blockSemi h' rfl (by simp [iStmtKinds]) hx hq htail, hxw⟩

/-- **The result-valued `if` statement** satisfies the statement contract, for every tree
triple. -/
theorem stmtRT_i (c a b : BTree) : StmtRT (iStmt c a b) := by
  refine ⟨?_, Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex.stmtLex_i c a b, ?_,
    stmtCursor_i c a b⟩
  · rw [show (iStmt c a b).wax = iWax c a b from rfl,
      Proofs.Wasm.Wax.Full.Decompile.Param.IteSourceLex.render_iStmt c a b]
    apply congrArg Except.ok
    apply String.ext
    simp [iStmt, String.toList_append]
  · have hc := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.size_le_kinds .i32 2 c
    have ha := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.size_le_stmtKinds .i32 a
    have hb := Proofs.Wasm.Wax.Full.Decompile.Param.EBlockSourceP.size_le_stmtKinds .i32 b
    simp only [iStmt, iStmtKinds, List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## Modules -/

open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip in
theorem parseString_render_mixedFn (rts : List (FieldSeg × String))
    (h : ∀ p ∈ rts, FieldRT p.1 p.2 ∨
      ∃ exp f tn t s ss, IdentOk f ':' = true ∧ IdentOk tn '(' = true ∧
        (∀ x ∈ s :: ss, StmtRT x) ∧ p = (fnSeg exp f tn t s ss, fnText exp f tn t s ss)) :
    ∃ s p, Render.render (rts.map (fun p => p.1.target)) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = rts.map (fun p => p.1.target) := by
  refine Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.parseString_render_fields rts
    (fun p hp => ?_)
  rcases h p hp with hrt | ⟨exp, f, tn, t, s, ss, hf, htn, hs, rfl⟩
  · exact hrt
  · exact fieldRT_fn exp f tn t s ss hf htn hs

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
