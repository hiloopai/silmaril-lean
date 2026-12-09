module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlockLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFnBodyRoundTrip
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamStmtListParse
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeRender
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeModuleRender
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTreeModule

@[expose] public section

/-! # Proofs: render and lex expressions composing operators and calls -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprText

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

/-! ## Render -/

theorem isIntLit_wax : ∀ e : CExpr, e.rlvl = 13 → Render.isIntLit e.wax = false
  | .lit _ _, h => by simp [CExpr.rlvl] at h
  | .var _, _ => by simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .fn _, _ => by simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .call _ _ _, _ => by simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .nil _, _ => by simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isIntLit]
  | .bin o a b, _ => by
    cases o <;> simp [CExpr.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.isIntLit, Convert.method]

theorem intercalate_tail : ∀ (s : String) (as : List CExpr),
    ", ".intercalate (s :: as.map fun a => String.ofList (a.text 2)) =
      s ++ String.ofList (CExpr.tailText as)
  | s, [] => by simp [CExpr.tailText]
  | s, b :: r => by
    rw [List.map_cons, String.intercalate_cons_cons, intercalate_tail]
    apply String.ext
    simp [CExpr.tailText, String.toList_append]

mutual
theorem render_c : ∀ (e : CExpr) (n p : Nat), p ≤ 13 →
    Render.expr n p e.wax = .ok (String.ofList (e.text p))
  | .var k, n, p, _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc,
      Convert.L, Render.expr, Render.desc, CExpr.text, pure, Except.pure]
  | .fn j, n, p, _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc,
      Convert.L, Render.expr, Render.desc, CExpr.text, pure, Except.pure]
  | .call j a as, n, p, hp => by
    have ha := render_c a n 2 (by omega)
    have hs := render_tail n as
    have hnp : ¬ p > Render.pPostfix := by simp [Render.pPostfix]; omega
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc,
      Convert.L, Render.expr, Render.desc, Render.exprs, Render.pAssign, ha, hs, bind,
      Except.bind, pure, Except.pure, Render.paren, hnp]
    rw [intercalate_tail]
    apply String.ext
    simp [CExpr.text, String.toList_append]
  | .nil j, n, p, hp => by
    have hnp : ¬ p > Render.pPostfix := by simp [Render.pPostfix]; omega
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Convert.ident, Located.noLoc,
      Convert.L, Render.expr, Render.desc, Render.exprs, bind, Except.bind, pure, Except.pure,
      Render.paren, hnp]
    apply String.ext
    simp [CExpr.text, String.toList_append]
  | .lit t b, n, p, hp => by
    have h13 : ¬ 13 < p := by omega
    simp only [CExpr.wax, CExpr.text, h13, ite_false]
    exact Proofs.Wasm.Wax.Full.LexInt.Lit.render_litWax n p t b
  | .bin o a b, n, p, hp => by
    have ha := render_c a n
    have hb := render_c b n
    by_cases hl : ∃ t c, a = .lit t c
    · obtain ⟨t, c, rfl⟩ := hl
      cases hr : isRot o
      · cases o <;> (try (rename_i s; cases s)) <;> simp [isRot] at hr <;>
        simp [CExpr.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
          Instr.ofDesc, Located.noLoc, Convert.L, Render.expr, Render.desc, hb, Render.binOp,
          bind, Except.bind, pure, Except.pure, Convert.signage, Render.signage, Render.pAdd,
          Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
          CExpr.text, binLvl, isRot, LexInt.binSpell, Render.paren, toString,
          Proofs.Wasm.Wax.Full.LexInt.Lit.render_litWax] <;>
        (rw [← String.toList_inj]; split <;> simp)
      · have hrw : (CExpr.bin o (.lit t c) b).wax = binBody o (litWax t c) b.wax := rfl
        rw [hrw, Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRender.render_rot_lit_any n p t o hr
          c b.wax _ (hb 2 (by omega))]
        cases o <;> simp [isRot] at hr <;>
        simp [CExpr.text, CExpr.rlvl, binLvl, isRot, rotName, Render.paren, Render.pPostfix] <;>
        (rw [← String.toList_inj]; by_cases h : 13 < p <;> simp [h])
    have hia : Render.isIntLit a.wax = false :=
      isIntLit_wax a (by cases a <;> simp_all [CExpr.rlvl])
    have hra : a.rlvl = 13 := by cases a <;> simp_all [CExpr.rlvl]
    cases o <;> (try (rename_i s; cases s)) <;>
    simp [CExpr.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Convert.ident, Located.noLoc, Convert.L, Convert.method,
      Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
      Except.bind, pure, Except.pure, Convert.signage, Render.signage, Render.pAdd,
      Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
      Render.pPostfix, Render.pAssign, CExpr.text, binLvl, isRot, LexInt.binSpell, rotName,
      Render.paren, toString, hia, hra] <;>
    (rw [← String.toList_inj]; split <;> simp)

theorem render_tail (n : Nat) : ∀ as : List CExpr,
    Render.exprs n (CExpr.waxs as) = .ok (as.map fun a => String.ofList (a.text 2))
  | [] => by simp [CExpr.waxs, Render.exprs, pure, Except.pure]
  | b :: r => by
    have hb := render_c b n 2 (by omega)
    have hr := render_tail n r
    simp [CExpr.waxs, Render.exprs, Render.pAssign, hb, hr, bind, Except.bind, pure,
      Except.pure]
end

/-! ## Lex -/

/-- The scalars that may follow an expression in this family. -/
def CFollow (c : Char) : Prop := c = ' ' ∨ c = ')' ∨ c = '.' ∨ c = ';' ∨ c = ','

/-- The first scalar of an expression's text. -/
def CHead (d : Char) : Prop := Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.HeadK d

theorem text_head : ∀ (p : Nat) (e : CExpr), ∃ d r, e.text p = d :: r ∧ CHead d
  | _, .var k => ⟨'x', _, by
      rw [CExpr.text, Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList'], .inl (.inl rfl)⟩
  | _, .fn j => ⟨'f', _, by
      rw [CExpr.text, Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList], .inr rfl⟩
  | _, .call j a as => ⟨'f', _, by
      rw [CExpr.text, Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList]; rfl, .inr rfl⟩
  | _, .nil j => ⟨'f', _, by
      rw [CExpr.text, Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList]; rfl, .inr rfl⟩
  | p, .lit t b => by
    simp only [CExpr.text]
    split
    · cases t
      · exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
      · exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
    · obtain ⟨d, r, h, hd⟩ := Proofs.Wasm.Wax.Full.LexInt.CTree.leafText_head t p b
      exact ⟨d, r, h, .inl hd⟩
  | p, .bin o a b => by
    simp only [CExpr.text]
    split
    · exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
    · split
      · obtain ⟨d, r, h, hd⟩ := text_head a.rlvl a
        exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := text_head (binLvl o) a
        exact ⟨d, _, by rw [h]; rfl, hd⟩

theorem chead_ne {d : Char} (hd : CHead d) : d ≠ ' ' ∧ d ≠ '\t' :=
  ⟨(Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.headK_ne hd).1,
    (Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.headK_ne hd).2.1⟩

section Tokens
variable {src : LexSource} {pre post : List Char}

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed)

theorem seg_lpar {d : Char} (h : src.chars.toList = pre ++ ['('] ++ d :: post)
    (hd : CHead d) : RunSeg src pre.length (pre.length + 1) 1 [.lparen] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.seg_lparenK h hd

theorem seg_lparR (h : src.chars.toList = pre ++ ['('] ++ ')' :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.lparen] :=
  seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_rpar {c : Char} (h : src.chars.toList = pre ++ [')'] ++ c :: post)
    (hc : CFollow c) : RunSeg src pre.length (pre.length + 1) 1 [.rparen] := by
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
  exact seg_fixed (s := ")") (c0 := ')') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_nm {c pc : Char} {x : String} {j : Nat}
    (hx : x.toList = pc :: '_' :: (toString j).toList) (hpc : pc = 'f' ∨ pc = 'x')
    (hc : c = '(' ∨ CFollow c) (h : src.chars.toList = pre ++ x.toList ++ c :: post) :
    RunSeg src pre.length (pre.length + x.toList.length) 1 [.ident x] := by
  have hcf : Lex.idCont c = false ∧ c ≠ '\\' := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hx] at h
  have := Proofs.Wasm.Wax.Full.LexInt.Call.seg_name_of j hpc hcf h
  rw [← hx, String.ofList_toList] at this
  rw [hx]; rw [hx] at this; exact this

end Tokens

theorem endsLit_recv (a : CExpr) (h : a.rlvl = 13) : CExpr.endsLit 13 a = false := by
  cases a with
  | lit => simp [CExpr.rlvl] at h
  | bin o _ _ =>
    simp only [CExpr.endsLit]
    by_cases hl : binLvl o < 13
    · simp [hl]
    · have : isRot o = true := by cases o <;> simp_all [binLvl, isRot]
      simp [hl, this]
  | _ => rfl

theorem cfollow_seg {c : Char} (hc : CFollow c) : ExprFollow c ∨ c = ',' := by
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr (.inl rfl)))
  · exact .inl (.inr (.inr (.inr rfl)))
  · exact .inr rfl

open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_space seg_op binSpell_head seg_dot
  seg_rotName rotName_toList) in
mutual
/-- **An expression**: production `Lex.run` reads `e.text p` as `e.kinds p` (`p ≤ 13`), before
any `CFollow` scalar, and before `.` only when the text does not end in literal digits. -/
theorem seg_c : ∀ (p : Nat) (e : CExpr) {src : LexSource} {pre post : List Char} {c : Char},
    p ≤ 13 → src.chars.toList = pre ++ e.text p ++ c :: post → CFollow c →
    (c = '.' → CExpr.endsLit p e = false) →
    ∃ m, RunSeg src pre.length (pre.length + (e.text p).length) m (e.kinds p)
  | _, .var k, src, pre, post, c, _, h, hc, _ => by
    simp only [CExpr.text, CExpr.kinds] at h ⊢
    exact ⟨1, seg_nm (Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList' k) (.inr rfl) (.inr hc) h⟩
  | _, .fn j, src, pre, post, c, _, h, hc, _ => by
    simp only [CExpr.text, CExpr.kinds] at h ⊢
    exact ⟨1, seg_nm (Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList j) (.inl rfl) (.inr hc) h⟩
  | _, .nil j, src, pre, post, c, _, h, hc, _ => by
    simp only [CExpr.text, CExpr.kinds] at h ⊢
    have s1 := seg_nm (src := src) (pre := pre)
      (Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList j) (.inl rfl) (.inl rfl)
      (post := ')' :: c :: post) (by rw [h]; simp)
    have s2 := seg_lparR (src := src) (pre := pre ++ (Convert.funcName j).toList)
      (post := c :: post) (by rw [h]; simp)
    have s3 := seg_rpar (src := src) (pre := pre ++ (Convert.funcName j).toList ++ ['('])
      (post := post) (c := c) (by rw [h]; simp) hc
    exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
      (by simp; omega) rfl (by simp)⟩
  | _, .call j a as, src, pre, post, c, _, h, hc, _ => by
    simp only [CExpr.text, CExpr.kinds] at h ⊢
    have s1 := seg_nm (src := src) (pre := pre)
      (Proofs.Wasm.Wax.Full.LexInt.Call.funcName_toList j) (.inl rfl) (.inl rfl)
      (post := a.text 2 ++ CExpr.tailText as ++ ')' :: c :: post) (by rw [h]; simp)
    obtain ⟨d, r, hA, hd⟩ := text_head 2 a
    have s2 := seg_lpar (src := src) (pre := pre ++ (Convert.funcName j).toList) (d := d)
      (post := r ++ CExpr.tailText as ++ ')' :: c :: post) (by rw [h, hA]; simp) hd
    obtain ⟨f1, fr, hf⟩ : ∃ f1 fr, CExpr.tailText as ++ ')' :: c :: post = f1 :: fr ∧
        CFollow f1 ∧ f1 ≠ '.' := by
      cases as with
      | nil => exact ⟨')', c :: post, by simp [CExpr.tailText], .inr (.inl rfl), by decide⟩
      | cons b bs => exact ⟨',', ' ' :: (b.text 2 ++ (CExpr.tailText bs ++ ')' :: c :: post)),
          by simp [CExpr.tailText], .inr (.inr (.inr (.inr rfl))), by decide⟩
    obtain ⟨n3, s3⟩ := seg_c 2 a (src := src) (pre := pre ++ (Convert.funcName j).toList ++ ['('])
      (post := fr) (c := f1) (by omega) (by rw [h, ← hf.1]; simp) hf.2.1
      (fun e => absurd e hf.2.2)
    obtain ⟨n4, s4⟩ := seg_tl as (src := src)
      (pre := pre ++ (Convert.funcName j).toList ++ ['('] ++ a.text 2) (post := c :: post)
      (by rw [h]; simp)
    have s5 := seg_rpar (src := src) (pre := pre ++ (Convert.funcName j).toList ++ ['('] ++
      a.text 2 ++ CExpr.tailText as) (post := post) (c := c) (by rw [h]; simp) hc
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
      (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl (by simp; omega) rfl
      (by simp)⟩
  | p, .lit t b, src, pre, post, c, hp, h, hc, hd => by
    have h13 : ¬ 13 < p := by omega
    simp only [CExpr.text, CExpr.kinds, h13, ite_false] at h ⊢
    exact Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.seg_leafK t p b h
      ⟨cfollow_seg hc, fun e => by simpa [CExpr.endsLit] using hd e⟩
  | p, .bin o a b, src, pre, post, c, hp, h, hc, hd => by
    -- the receiver or left operand, before `.` or a space
    have sA : ∀ (pre' post' : List Char), src.chars.toList = pre' ++ a.text a.rlvl ++ '.' :: post' →
        ∃ m, RunSeg src pre'.length (pre'.length + (a.text a.rlvl).length) m (a.kinds a.rlvl) := by
      intro pre' post' h'
      by_cases hl : ∃ t c, a = .lit t c
      · obtain ⟨t, c, rfl⟩ := hl
        simp only [CExpr.rlvl, CExpr.text, CExpr.kinds, show 13 < 14 from by omega, ite_true]
          at h' ⊢
        exact Proofs.Wasm.Wax.Full.LexInt.CTree.seg_recv t c h'
      · have hra : a.rlvl = 13 := by cases a <;> simp_all [CExpr.rlvl]
        rw [hra] at h' ⊢
        exact seg_c 13 a (by omega) h' (.inr (.inr (.inl rfl))) (fun _ => endsLit_recv a hra)
    have hbody : ∀ (pre' post' : List Char) (c' : Char),
        src.chars.toList = pre' ++ (if isRot o then
          a.text a.rlvl ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
        else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)) ++
          c' :: post' → CFollow c' →
        (c' = '.' → isRot o = false → CExpr.endsLit (binLvl o + 1) b = false) →
        ∃ m, RunSeg src pre'.length (pre'.length + (if isRot o then
          a.text a.rlvl ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
        else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' ::
          b.text (binLvl o + 1)).length)
          m (if isRot o then
            a.kinds a.rlvl ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
          else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)) := by
      intro pre' post' c' h' hc' hd'
      cases hr : isRot o
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        have hl10 := Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop.binLvl_le o hr
        obtain ⟨d, r, hS, hd1, hd2⟩ := binSpell_head hr
        obtain ⟨e0, r0, hB, he⟩ := text_head (binLvl o + 1) b
        obtain ⟨n1, s1⟩ := seg_c (binLvl o) a (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1) ++ c' :: post')
          (c := ' ') (by omega) (by rw [h']; simp) (.inl rfl) (fun e => by simp at e)
        have s2 := seg_space (src := src) (pre := pre' ++ a.text (binLvl o))
          (post := r ++ ' ' :: b.text (binLvl o + 1) ++ c' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ a.text (binLvl o) ++ [' '])
          (post := b.text (binLvl o + 1) ++ c' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ a.text (binLvl o) ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ c' :: post') (d := e0) (by rw [h', hB]; simp) (chead_ne he).1
          (chead_ne he).2
        obtain ⟨n5, s5⟩ := seg_c (binLvl o + 1) b (src := src)
          (pre := pre' ++ a.text (binLvl o) ++ [' '] ++ (binSpell o).toList ++ [' '])
          (post := post') (c := c') (by omega) (by rw [h']; simp) hc' (fun e => hd' e hr)
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
          (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl
          (by simp; omega) rfl (by simp)⟩
      · simp only [hr, ↓reduceIte] at h' ⊢
        obtain ⟨e0, r0, hB, he⟩ := text_head 2 b
        obtain ⟨x, hx, -⟩ := rotName_toList (o := o)
        obtain ⟨n1, s1⟩ := sA pre' ((rotName o).toList ++ '(' :: b.text 2 ++ ')' :: c' :: post')
          (by rw [h']; simp)
        have s2 := seg_dot (src := src) (pre := pre' ++ a.text a.rlvl)
          (post := ['o', 't', x] ++ '(' :: b.text 2 ++ ')' :: c' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ a.text a.rlvl ++ ['.'])
          (post := b.text 2 ++ ')' :: c' :: post') o (by rw [h']; simp)
        have s4 := seg_lpar (src := src)
          (pre := pre' ++ a.text a.rlvl ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: c' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_c 2 b (src := src)
          (pre := pre' ++ a.text a.rlvl ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := c' :: post') (c := ')') (by omega) (by rw [h']; simp) (.inr (.inl rfl))
          (fun e => by simp at e)
        have s6 := seg_rpar (src := src)
          (pre := pre' ++ a.text a.rlvl ++ ['.'] ++ (rotName o).toList ++ ['('] ++ b.text 2)
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp))
          s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
          (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    simp only [CExpr.text, CExpr.kinds] at h ⊢
    by_cases hp' : binLvl o < p
    · simp only [hp', ↓reduceIte] at h ⊢
      obtain ⟨d, r, hBt, hd⟩ : ∃ d r, (if isRot o then
          a.text a.rlvl ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
        else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)) =
          d :: r ∧ CHead d := by
        split
        · obtain ⟨d, r, h, hd⟩ := text_head a.rlvl a
          exact ⟨d, _, by rw [h]; rfl, hd⟩
        · obtain ⟨d, r, h, hd⟩ := text_head (binLvl o) a
          exact ⟨d, _, by rw [h]; rfl, hd⟩
      have s1 := seg_lpar (src := src) (pre := pre) (d := d)
        (post := r ++ ')' :: c :: post) (by rw [h, hBt]; simp) hd
      obtain ⟨n2, s2⟩ := hbody (pre ++ ['(']) (c :: post) ')' (by rw [h]; simp)
        (.inr (.inl rfl)) (fun e => by simp at e)
      have s3 := seg_rpar (src := src) (pre := pre ++ ['('] ++ (if isRot o then
          a.text a.rlvl ++ '.' :: (rotName o).toList ++ '(' :: b.text 2 ++ [')']
        else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)))
        (post := post) (c := c) (by rw [h]; simp) hc
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp', ↓reduceIte] at h ⊢
      exact hbody pre post c h hc (fun e hr => by
        have := hd e; simp only [CExpr.endsLit, hp', hr, ite_false, Bool.false_eq_true] at this
        exact this)

/-- **Further arguments**, each `", "` then an argument, before `)`. -/
theorem seg_tl : ∀ (as : List CExpr) {src : LexSource} {pre post : List Char},
    src.chars.toList = pre ++ CExpr.tailText as ++ ')' :: post →
    ∃ m, RunSeg src pre.length (pre.length + (CExpr.tailText as).length) m
      (CExpr.tailKinds as)
  | [], src, pre, post, h => ⟨0, by
      simpa [CExpr.tailText, CExpr.tailKinds] using RunSeg.refl (src := src) pre.length⟩
  | b :: r, src, pre, post, h => by
    simp only [CExpr.tailText, CExpr.tailKinds] at h ⊢
    have s1 := Proofs.Wasm.Wax.Full.LexInt.Call.seg_comma (src := src) (pre := pre)
      (post := b.text 2 ++ CExpr.tailText r ++ ')' :: post) (by rw [h]; simp)
    obtain ⟨e0, r0, hB, he⟩ := text_head 2 b
    have s2 := seg_space (src := src) (pre := pre ++ [',']) (d := e0)
      (post := r0 ++ CExpr.tailText r ++ ')' :: post) (by rw [h, hB]; simp) (chead_ne he).1
      (chead_ne he).2
    obtain ⟨f1, fr, hf⟩ : ∃ f1 fr, CExpr.tailText r ++ ')' :: post = f1 :: fr ∧ CFollow f1 ∧
        f1 ≠ '.' := by
      cases r with
      | nil => exact ⟨')', post, by simp [CExpr.tailText], .inr (.inl rfl), by decide⟩
      | cons b' bs => exact ⟨',', ' ' :: (b'.text 2 ++ (CExpr.tailText bs ++ ')' :: post)),
          by simp [CExpr.tailText], .inr (.inr (.inr (.inr rfl))), by decide⟩
    obtain ⟨n3, s3⟩ := seg_c 2 b (src := src) (pre := pre ++ [',', ' ']) (post := fr) (c := f1)
      (by omega) (by rw [h, ← hf.1]; simp) hf.2.1 (fun e => absurd e hf.2.2)
    obtain ⟨n4, s4⟩ := seg_tl r (src := src) (pre := pre ++ [',', ' '] ++ b.text 2) (post := post)
      (by rw [h]; simp)
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp))
      s4 (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
end

/-! ## The size bridge, token facts and ASCII -/

mutual
/-- **The size bridge**: an expression has at most one node per token. -/
theorem size_le_kinds : ∀ (p : Nat) (e : CExpr), e.size ≤ (e.kinds p).length
  | _, .var _ => by simp [CExpr.size, CExpr.kinds]
  | _, .fn _ => by simp [CExpr.size, CExpr.kinds]
  | _, .nil _ => by simp [CExpr.size, CExpr.kinds]
  | p, .lit t b => by
    obtain ⟨u, r, h, -⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.kinds_head p
      (.lit t b)
    simp [CExpr.size, h]
  | _, .call _ a as => by
    have ha := size_le_kinds 2 a
    have hs := size_le_tail as
    simp only [CExpr.size, CExpr.kinds, List.length_cons, List.length_append, List.length_nil]
    omega
  | p, .bin o a b => by
    have ha := size_le_kinds a.rlvl a
    have ha' := size_le_kinds (binLvl o) a
    have hb := size_le_kinds 2 b
    have hb' := size_le_kinds (binLvl o + 1) b
    simp only [CExpr.size, CExpr.kinds]
    split <;> split <;> simp only [List.length_cons, List.length_append, List.length_nil] <;>
      omega

theorem size_le_tail : ∀ as : List CExpr, CExpr.listSize as ≤ (CExpr.tailKinds as).length
  | [] => by simp [CExpr.listSize, CExpr.tailKinds]
  | b :: r => by
    have hb := size_le_kinds 2 b
    have hr := size_le_tail r
    simp only [CExpr.listSize, CExpr.tailKinds, List.length_cons, List.length_append]
    omega
end

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse (stmtSafe) in
mutual
theorem kinds_safe : ∀ (p : Nat) (e : CExpr), (e.kinds p).all stmtSafe = true
  | _, .var _ => rfl
  | _, .fn _ => rfl
  | _, .nil _ => by
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    simp only [CExpr.kinds]
    simp [hid]
    decide
  | p, .lit t b => by
    have hint : ∀ x, stmtSafe (.int x) = true := fun _ => rfl
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    have hm : stmtSafe .minus = true := rfl
    have hl : stmtSafe .lparen = true := rfl
    have hr : stmtSafe .rparen = true := rfl
    have hc : stmtSafe .colon = true := rfl
    simp only [CExpr.kinds]
    split <;> cases t <;>
      simp only [LexInt.recvKinds, LexInt.leafKinds, LexInt.signedKinds] <;> split <;>
      cases LexInt.litNeg b <;> simp [hint, hid, hm, hl, hr, hc]
  | _, .call _ a as => by
    have ha := kinds_safe 2 a
    have hs := tail_safe as
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    simp only [CExpr.kinds]
    simp [List.all_append, ha, hs, hid]
    decide
  | p, .bin o a b => by
    have ha := kinds_safe a.rlvl a
    have ha' := kinds_safe (binLvl o) a
    have hb := kinds_safe 2 b
    have hb' := kinds_safe (binLvl o + 1) b
    have ht : stmtSafe (binTok o) = true := by
      cases o <;> (try rename_i s; cases s) <;> rfl
    have hid : ∀ x, stmtSafe (.ident x) = true := fun _ => rfl
    simp only [CExpr.kinds]
    split <;> split <;> simp [List.all_append, ha, ha', hb, hb', ht, hid] <;> decide

theorem tail_safe : ∀ as : List CExpr, (CExpr.tailKinds as).all stmtSafe = true
  | [] => rfl
  | b :: r => by
    have hb := kinds_safe 2 b
    have hr := tail_safe r
    simp only [CExpr.tailKinds]
    simp [List.all_append, hb, hr]
    decide
end

mutual
theorem text_ascii : ∀ (p : Nat) (e : CExpr),
    (e.text p).all (fun c => decide (c.toNat < 128)) = true
  | _, .var k => by
    have := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.var k)
    simp only [CExpr.text, List.all_eq_true, decide_eq_true_eq]
    simpa [GenCall.text] using this
  | _, .fn j => by
    have := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.call j [])
    simp only [CExpr.text, List.all_eq_true, decide_eq_true_eq]
    intro x hx
    exact this x (by simp [GenCall.text, hx])
  | _, .nil j => by
    have := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.call j [])
    simp only [CExpr.text, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨?_, by decide⟩
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx
    exact this x (by simp [GenCall.text, hx])
  | p, .lit t b => by
    simp only [CExpr.text]
    split
    · exact List.all_eq_true.mpr fun c hc => by
        simpa using Proofs.Wasm.Wax.Full.LexInt.CTreeModule.recvText_ascii t b c hc
    · exact List.all_eq_true.mpr fun c hc => by
        simpa using Proofs.Wasm.Wax.Full.LexInt.CTreeModule.leafText_ascii t p b c hc
  | _, .call j a as => by
    have hf := Silmaril.Proofs.Wasm.Wax.Full.LexInt.CallModule.text_ascii (.call j [])
    have ha := text_ascii 2 a
    have hs := tail_ascii as
    simp only [CExpr.text, List.all_append, List.all_cons, ha, hs, Bool.and_true, Bool.true_and,
      List.all_nil]
    refine Bool.and_eq_true_iff.mpr ⟨?_, by decide⟩
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro x hx
    exact hf x (by simp [GenCall.text, hx])
  | p, .bin o a b => by
    have hs : (binSpell o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      cases o <;> (try (rename_i s; cases s)) <;> decide
    have hrot : (rotName o).toList.all (fun c => decide (c.toNat < 128)) = true := by
      obtain ⟨x, hx, hxv⟩ := Proofs.Wasm.Wax.Full.LexInt.OpTree.rotName_toList (o := o)
      rw [hx]; rcases hxv with rfl | rfl <;> decide
    simp only [CExpr.text]
    split <;> split <;> simp [List.all_append, List.all_cons, text_ascii _ a, text_ascii _ b, hs,
      hrot]

theorem tail_ascii : ∀ as : List CExpr,
    (CExpr.tailText as).all (fun c => decide (c.toNat < 128)) = true
  | [] => rfl
  | b :: r => by
    simp [CExpr.tailText, List.all_append, text_ascii 2 b, tail_ascii r]
end

/-! ## The statement contract -/

theorem block_wax : ∀ e : CExpr,
    Render.isBlockLike e.wax = false ∧ Render.startsWithBlock e.wax = false
  | .var _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike,
      Render.startsWithBlock]
  | .fn _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike,
      Render.startsWithBlock]
  | .call _ _ _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike,
      Render.startsWithBlock]
  | .nil _ => by
    simp [CExpr.wax, Convert.mk, Instr.noLoc, Instr.ofDesc, Render.isBlockLike,
      Render.startsWithBlock]
  | .lit t b =>
    ⟨Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.isBlockLike_cwax (CTree.lit b),
      Proofs.Wasm.Wax.Full.Decompile.Param.CTreeModuleRender.startsWithBlock_cwax
        (CTree.lit b)⟩
  | .bin o a b => by
    have ha := block_wax a
    cases o <;> simp_all [CExpr.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc,
      Instr.ofDesc, Render.startsWithBlock, Convert.method, Render.isBlockLike]

theorem stmts_e (e : CExpr) :
    Render.stmts 1 [(eStmt e).wax] = .ok ("    " ++ String.ofList (eStmt e).text ++ ";\n") := by
  simp only [eStmt, Render.stmts, render_c e 1 Render.pStmt (by decide), (block_wax e).2, bind,
    Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  apply String.ext
  simp [Render.indent, Render.pStmt, String.toList_append]

theorem stmtLex_e (e : CExpr) : StmtLex (eStmt e).lex := by
  obtain ⟨d, r, hd, hh⟩ := text_head 1 e
  refine ⟨⟨d, r, by simp [eStmt, FnBodyRoundTrip.BodyStmt.lex, hd], (chead_ne hh).1,
    (chead_ne hh).2⟩, ?_, ?_⟩
  · intro c hc
    have := List.all_eq_true.mp (text_ascii 1 e) c hc
    simpa using this
  · intro src pre post h
    obtain ⟨m, hm⟩ := seg_c 1 e (src := src) (pre := pre) (post := post) (c := ';') (by omega) h
      (.inr (.inr (.inr (.inl rfl)))) (fun e => by simp at e)
    exact ⟨m, hm.congr rfl rfl rfl
      (Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.kinds_low e 1 (by omega))⟩

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse (stmtSafe) in
theorem stmtCursor_e (e : CExpr) : FnBodyRoundTrip.StmtCursor (eStmt e) := by
  intro ts n j k r es bs hn h htail
  simp only [eStmt] at hn h htail ⊢
  obtain ⟨x, kk, hx, hw, hk⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.frun_expr_c e
    (n - 2 - 64 * e.size) 0 .semi r j h (Or.inl (by simp))
  rw [show n - 2 - 64 * e.size + 64 * e.size = n - 2 by omega] at hx
  have hq : (KL ts).drop (j + (e.kinds 0).length) = .semi :: r := fdrop_add h
  obtain ⟨u, rr, hkd, hu, -⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.kinds_head 0 e
  have hpos : j < j + (e.kinds 0).length := by rw [hkd]; simp
  have lit : StmtListParse.LitHead u → ∃ y b, StmtBlockParse.BlkSeq ts n j (y :: es) (b :: bs) k ∧
      relocInstr Loc.dummy y = e.wax := by
    intro ht
    have h2 : (KL ts).drop j = u :: (rr ++ .semi :: r) := by rw [h, hkd]; rfl
    have hst := StmtListParse.statement_lit h2 ht hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt h2
      (Proofs.Wasm.Wax.Full.Decompile.Param.StmtListParse.stmtHead_lit ht) hpos hst hq htail, hw⟩
  rcases hu with rfl | rfl | ⟨_, rfl⟩ | ⟨x0, rfl⟩
  · exact lit (Or.inr (Or.inl rfl))
  · exact lit (Or.inl rfl)
  · exact lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
  · obtain ⟨t1, r1, h1⟩ : ∃ t1 r1, rr ++ .semi :: r = t1 :: r1 := by
      cases rr with
      | nil => exact ⟨_, _, rfl⟩
      | cons y ys => exact ⟨_, _, rfl⟩
    have hsafe : stmtSafe t1 = true := by
      cases rr with
      | nil => simp at h1; rw [← h1.1]; rfl
      | cons y ys =>
        simp at h1
        have := kinds_safe 0 e
        rw [hkd, List.all_cons, Bool.and_eq_true, List.all_eq_true] at this
        exact this.2 t1 (by simp [h1.1])
    simp only [stmtSafe, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hsafe
    have h2 : (KL ts).drop j = .ident x0 :: t1 :: r1 := by rw [h, hkd, List.cons_append, h1]
    have hst := StmtListParse.statement_ident h2 hsafe.1 hsafe.2 hx hk
    rw [show n - 2 + 2 = n by omega] at hst
    exact ⟨x, false, StmtBlockParse.BlkSeq.stmt h2 (StmtListParse.stmtHead_ident x0) hpos hst
      hq htail, hw⟩

/-- **Every expression composing operators and calls** satisfies the statement contract. -/
theorem stmtRT_e (e : CExpr) : FnBodyRoundTrip.StmtRT (eStmt e) := by
  refine ⟨stmts_e e, stmtLex_e e, ?_, stmtCursor_e e⟩
  have := size_le_kinds 0 e
  simp only [eStmt]
  omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CExprText
