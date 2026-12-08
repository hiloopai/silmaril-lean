module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDFn
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprKTrees
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprKTrees.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

/-! ## The declaration `let x_k: T` -/

theorem stmtRT_decl (t : IntType) (k : Nat) : StmtRT (declStmt t k) := by
  refine ⟨?_, ⟨⟨'l', _, rfl, by decide, by decide⟩, ?_, ?_⟩, by simp [declStmt, DStmt.kinds], ?_⟩
  · have hr := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.render_dstmt 1 t (.decl k)
    have hb := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.dstmt_startsWithBlock t (.decl k)
    simp only [declStmt, Render.stmts, hr, hb, bind, Except.bind, pure, Except.pure,
      Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    apply String.ext
    simp [Render.indent, Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.dtext,
      String.toList_append]
  · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.dtext_ascii t (.decl k)
  · intro src pre post h
    exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DFnP.seg_decl t k h
  · intro ts n j q r es bs hn h htail
    simp only [declStmt, DStmt.kinds] at hn h htail ⊢
    have h' : (KL ts).drop j = .let_ :: .ident (Convert.localName k) :: .colon ::
        .ident (tyName t) :: .semi :: r := by rw [h]; rfl
    have hT : ∃ T : SType, T.name = tyName t ∧ T.full = Convert.numType (.int t) := by
      cases t
      · exact ⟨.i32, rfl, rfl⟩
      · exact ⟨.i64, rfl, rfl⟩
    obtain ⟨T, hTn, hTf⟩ := hT
    rw [← hTn] at h'
    obtain ⟨l, l', hst⟩ := StmtListParse.statement_let_decl (n := n - 1) h' (by simp)
    rw [show n - 1 + 1 = n by omega] at hst
    have hq : (KL ts).drop (j + 4) = .semi :: r := by
      have := fdrop_add h
      simpa using this
    refine ⟨_, false, StmtBlockParse.BlkSeq.stmt h' StmtListParse.stmtHead_let (by omega) hst
      hq (by simpa using htail), ?_⟩
    simp [DStmt.wax, hTf, mkI, Convert.mk, Convert.ident, Convert.L, Located.noLoc, Instr.noLoc,
      Instr.ofDesc, relocInstr]
    cases t <;> simp [relocDesc, relocIdent, relocValType, relocHints, Convert.numType] <;> rfl

/-! ## The write `x_k = e` -/

theorem render_set (k : Nat) (e : CExpr) :
    Render.stmts 1 [(setStmt k e).wax] =
      .ok ("    " ++ String.ofList (setStmt k e).text ++ ";\n") := by
  have hr := render_c e 1 Render.pAssign (by decide)
  simp only [setStmt, Render.stmts, Render.expr, Render.desc, Convert.mk, Instr.noLoc,
    Instr.ofDesc, Convert.ident, Convert.L, Located.noLoc, hr, bind, Except.bind, pure,
    Except.pure, Render.startsWithBlock, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply String.ext
  simp [Render.indent, Render.paren, Render.pStmt, Render.pAssign, String.toList_append]

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree in
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call in
theorem seg_set {src : LexSource} {pre post : List Char} (k : Nat) (e : CExpr)
    (h : src.chars.toList = pre ++ (setStmt k e).text ++ ';' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (setStmt k e).text.length) n
      ([.ident (Convert.localName k), .equal] ++ e.kinds 2) := by
  have hx := localName_toList' k
  obtain ⟨d, r, hd, hd'⟩ := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.text_head 2 e
  have hne := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.headK_ne hd'
  have h' : src.chars.toList = pre ++ ('x' :: '_' :: (toString k).toList) ++ ' ' ::
      ('=' :: ' ' :: (e.text 2 ++ ';' :: post)) := by
    rw [h]; simp [setStmt, hx]
  have s1 := seg_name (pre := pre) k (.inr rfl) (.inr (.inl rfl)) h'
  have s2 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList)) (d := '=')
    (post := ' ' :: (e.text 2 ++ ';' :: post)) (by rw [h']; simp) (by decide) (by decide)
  have s3 := seg_fixed (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' '])
    (s := "=") (t := .equal) (c0 := '=') (rest := []) (c := ' ')
    (post := e.text 2 ++ ';' :: post) (by decide) (by decide) (by rw [h']; simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 := seg_space (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '='])
    (d := d) (post := r ++ ';' :: post) (by rw [h', hd]; simp) hne.1 hne.2.1
  obtain ⟨n5, s5⟩ := seg_c 2 e
    (pre := pre ++ ('x' :: '_' :: (toString k).toList) ++ [' ', '=', ' '])
    (post := post) (c := ';') (by decide) (by rw [h']; simp) (.inr (.inr (.inr (.inl rfl))))
    (fun e => by simp at e)
  refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega))
    s4 (by simp; omega)) s5 (by simp; omega)).congr rfl ?_ rfl ?_⟩
  · simp [setStmt, hx]; omega
  · rw [show String.ofList ('x' :: '_' :: (toString k).toList) = Convert.localName k by
      rw [← hx, String.ofList_toList]]
    simp

theorem stmtLex_set (k : Nat) (e : CExpr) : StmtLex (setStmt k e).lex := by
  refine ⟨⟨'x', _, by
      simp [setStmt, BodyStmt.lex, Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList' k]
      rfl, by decide, by decide⟩, ?_, ?_⟩
  · intro c hc
    simp only [setStmt, BodyStmt.lex, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k) c hc
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BStmtText.lit_ascii (by decide) c hc
    · simpa using List.all_eq_true.mp
        (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprText.text_ascii 2 e) c hc
  · intro src pre post h
    obtain ⟨n, hs⟩ := seg_set k e h
    exact ⟨n, hs.congr rfl rfl rfl (by
      simp [setStmt, BodyStmt.lex,
        Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.kinds_low e 2 (by omega)])⟩

theorem stmtCursor_set (k : Nat) (e : CExpr) : StmtCursor (setStmt k e) := by
  intro ts n j q r es bs hn h htail
  simp only [setStmt] at hn h htail ⊢
  have h2 : (KL ts).drop (j + 2) = e.kinds 0 ++ .semi :: r := by
    have := fdrop_add (l := [.ident (Convert.localName k), .equal]) (by simpa using h)
    simpa using this
  obtain ⟨x, kk, hx, hw, -⟩ := frun_expr_c e (n - 1 - 64 * e.size) 0 .semi r (j + 2) h2
    (Or.inl (by simp))
  rw [show n - 1 - 64 * e.size + 64 * e.size = n - 1 by omega] at hx
  have h' : (KL ts).drop j = .ident (Convert.localName k) :: .equal :: (e.kinds 0 ++ .semi :: r) :=
    by simpa using h
  obtain ⟨l, l', hst⟩ := StmtListParse.statement_set h' hx
  rw [show n - 1 + 1 = n by omega] at hst
  have hq : (KL ts).drop (j + 2 + (e.kinds 0).length) = .semi :: r := fdrop_add h2
  refine ⟨_, false, StmtBlockParse.BlkSeq.stmt h' (StmtListParse.stmtHead_ident _) (by omega) hst
    hq (by convert htail using 1; simp; omega), ?_⟩
  simp [mkI, Convert.mk, Convert.ident, Convert.L, Located.noLoc, Instr.noLoc, Instr.ofDesc,
    relocInstr, relocDesc, relocIdent, relocHints, hw]

theorem stmtRT_set (k : Nat) (e : CExpr) : StmtRT (setStmt k e) := by
  refine ⟨render_set k e, stmtLex_set k e, ?_, stmtCursor_set k e⟩
  have := size_le_kinds 0 e
  simp only [setStmt, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## Functions and modules -/

theorem lcSplit_cons (f : LCFn) : (lcSplit f).1 :: (lcSplit f).2 = lcBody f := by
  unfold lcSplit lcBody
  split <;> simp_all

theorem stmtRT_lcBody (f : LCFn) : ∀ x ∈ lcBody f, StmtRT x := by
  intro x hx
  simp only [lcBody, lcPre, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton] at hx
  rcases hx with (⟨j, -, rfl⟩ | ⟨w, -, rfl⟩) | rfl
  · exact stmtRT_decl _ _
  · exact stmtRT_set _ _
  · exact stmtRT_e _

theorem fieldRT_lcfn (i : Nat) (f : LCFn) (name : String) :
    FieldRT (lcfnRT i f name).1 (lcfnRT i f name).2 :=
  fieldRT_fn _ _ _ _ _ _ (CExprKTrees.identOk_funcName i)
    (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.identOk_typeName f.t).1
    (fun x hx => stmtRT_lcBody f x (by rw [← lcSplit_cons]; exact hx))

theorem fieldRT_lcRts (fs : List (String × LCFn)) : ∀ p ∈ lcRts fs, FieldRT p.1 p.2 := by
  have hty : ∀ t, FieldRT (CExprKTrees.ktypeRT t).1 (CExprKTrees.ktypeRT t).2 := fun t =>
    FuncTypeRoundTrip.fieldRT_typeDecl _ _ _
      (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.identOk_typeName t).2
  intro p hp
  simp only [lcRts, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨⟨⟨name, f⟩, i⟩, _, rfl⟩
  · exact hty _
  · exact hty _
  · exact fieldRT_lcfn i f name

theorem wax_toCL {t : IntType} {n : Nat} (c : LCTree t n) : (toCL c).wax = c.wax := by
  induction c with
  | «local» k => rfl
  | lit b => rfl
  | bin o a b iha ihb => simp [toCL, CExpr.wax, LCTree.wax, iha, ihb]
  | call j a b iha ihb => simp [toCL, CExpr.wax, CExpr.waxs, LCTree.wax, iha, ihb]

private theorem localName_zero : Convert.localName 0 = "x_0" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

private theorem localName_one : Convert.localName 1 = "x_1" := by
  simp only [Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem wax_lcBody (f : LCFn) : (lcBody f).map BodyStmt.wax = lcWax f := by
  simp [lcBody, lcPre, lcWax, declStmt, setStmt, eStmt, wax_toCL, Function.comp_def]

theorem targets_lcRts (fs : List (String × LCFn)) :
    (lcRts fs).map (fun p => p.1.target) = lcAst fs := by
  have hf : ∀ i (f : LCFn) name, (lcfnRT i f name).1.target = lcFnField i f name := by
    intro i f name
    simp only [lcfnRT, fnSeg, fbWax]
    rw [lcSplit_cons, wax_lcBody]
    simp [fnTarget, lcFnField, expAttrs, localName_zero, localName_one]
  simp [lcRts, lcAst, Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprKTrees.target_ktypeRT, hf,
    Function.comp_def]

theorem parseString_render (fs : List (String × LCFn)) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = lcAst fs := by
  have h := SourceModule.parseString_render_module (lcRts fs)
    (fun p hp => .inl (fieldRT_lcRts fs p hp))
  rwa [targets_lcRts] at h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprLCall
