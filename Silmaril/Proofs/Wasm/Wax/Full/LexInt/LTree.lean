module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.LTree.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call

@[expose] public section

/-! # Proofs: render and lex an operator tree over any local

A port of `LexInt.OpTree`'s proofs to `LTree N`. The lexing step lemmas for operators, spaces,
parentheses, `.` and rotation names are reused from `LexInt.OpTree` (read-only). The new piece is
the leaf: `x_k` for any `k` is one identifier token before any `ExprFollow` scalar (`seg_leaf`,
from `LexInt.Call.seg_name_of`).

* `render_ltree`: the production renderer prints `ltext p c`, by induction over the tree.
* `seg_ltree`: production `Lex.run` reads `ltext p c` as `LTree.kinds p c` before any `ExprFollow`
  scalar.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open PF PF2 PF3 PF4 PF5 PF8 PR
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call (seg_name_of localName_toList')
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed best_fixed_start seg_slash seg_space
  seg_lparen seg_rparen seg_op seg_dot rotName_toList seg_rotName binSpell_head head_ne)

variable {N : Nat}

/-! ## Rendering -/

set_option linter.unusedSimpArgs false in
theorem render_ltree (n : Nat) : ∀ (e : (LTree N)) (p : Nat),
    Render.expr n p e.wax = .ok (String.ofList (ltext p e))
  | .local k, p => by
    simp [LTree.wax, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc, Decompile.Convert.ident,
      Located.noLoc, Decompile.Convert.L, Render.expr, Render.desc, ltext]
    rfl
  | .bin o a b, p => by
    have ha := render_ltree n a
    have hb := render_ltree n b
    have hia : Render.isIntLit a.wax = false := by
      cases a <;> (try rename_i o' _ _; cases o') <;> rfl
    cases o <;> (try (rename_i s; cases s)) <;>
    simp [LTree.wax, binBody, Decompile.Convert.intBinOp, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Decompile.Convert.ident, Located.noLoc, Decompile.Convert.L,
      Decompile.Convert.method, Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
      Except.bind, pure, Except.pure, Decompile.Convert.signage, Render.signage, Render.pAdd,
      Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
      Render.pPostfix, Render.pAssign, ltext, binLvl, isRot, binSpell, rotName, Render.paren,
      toString, hia] <;>
    (rw [← String.toList_inj]; split <;> simp)

/-! ## Shape of the text -/

theorem ltext_head : ∀ (e : (LTree N)) (p : Nat),
    ∃ d r, ltext p e = d :: r ∧ (d = 'x' ∨ d = '(')
  | .local k, _ => by
    exact ⟨'x', '_' :: (toString k.val).toList, by simp only [ltext, localName_toList'], .inl rfl⟩
  | .bin o a b, p => by
    simp only [ltext]
    split
    · exact ⟨'(', _, rfl, .inr rfl⟩
    · split
      · obtain ⟨d, r, h, hd⟩ := ltext_head a 13
        exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := ltext_head a (binLvl o)
        exact ⟨d, _, by rw [h]; rfl, hd⟩

/-! ## One-token segments -/

section Tokens

variable {src : LexSource} {pre post : List Char}

theorem seg_leaf (k : Fin N) {c : Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.localName k.val).toList ++ c :: post)
    (hc : ExprFollow c) :
    RunSeg src pre.length (pre.length + (Decompile.Convert.localName k.val).toList.length) 1
      [.ident (Decompile.Convert.localName k.val)] := by
  rw [localName_toList'] at h ⊢
  have hxs : String.ofList ('x' :: '_' :: (toString k.val).toList) =
      Decompile.Convert.localName k.val := by
    rw [← localName_toList', String.ofList_toList]
  rw [← hxs]
  exact seg_name_of k.val (.inr rfl) (by rcases hc with rfl | rfl | rfl | rfl <;> decide) h

end Tokens

/-! ## The tree -/

/-- The text of a node without its parentheses. -/
def bodyText (o : Silmaril.Wasm.IntBinOp) (a b : (LTree N)) : List Char :=
  if isRot o then ltext 13 a ++ '.' :: (rotName o).toList ++ '(' :: ltext 2 b ++ [')']
  else ltext (binLvl o) a ++ ' ' :: (binSpell o).toList ++ ' ' :: ltext (binLvl o + 1) b

/-- The kinds of a node without its parentheses. -/
def bodyKinds (o : Silmaril.Wasm.IntBinOp) (a b : (LTree N)) : List Token :=
  if isRot o then a.kinds 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
  else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)

theorem ltext_bin (p : Nat) (o : Silmaril.Wasm.IntBinOp) (a b : (LTree N)) :
    ltext p (.bin o a b) =
      if binLvl o < p then '(' :: (bodyText o a b ++ [')']) else bodyText o a b := rfl

theorem kinds_bin (p : Nat) (o : Silmaril.Wasm.IntBinOp) (a b : (LTree N)) :
    (LTree.bin o a b).kinds p =
      if binLvl o < p then .lparen :: (bodyKinds o a b ++ [.rparen]) else bodyKinds o a b := rfl

theorem bodyText_head (o : Silmaril.Wasm.IntBinOp) (a b : (LTree N)) :
    ∃ d r, bodyText o a b = d :: r ∧ (d = 'x' ∨ d = '(') := by
  unfold bodyText
  split
  · obtain ⟨d, r, h, hd⟩ := ltext_head a 13
    exact ⟨d, _, by rw [h]; rfl, hd⟩
  · obtain ⟨d, r, h, hd⟩ := ltext_head a (binLvl o)
    exact ⟨d, _, by rw [h]; rfl, hd⟩

/-- **The operator tree:** production `Lex.run` reads `ltext p e` as `LTree.kinds p e`, at any
scalar index, when it is followed by one of the four `ExprFollow` scalars. -/
theorem seg_ltree : ∀ (e : (LTree N)) (p : Nat) {src : LexSource} {pre post : List Char}
    {c : Char}, src.chars.toList = pre ++ ltext p e ++ c :: post → ExprFollow c →
    ∃ n, RunSeg src pre.length (pre.length + (ltext p e).length) n (e.kinds p)
  | .local k, _, _, _, _, _, h, hc => ⟨1, seg_leaf k h hc⟩
  | .bin o a b, p, src, pre, post, c, h, hc => by
    have hbody : ∀ (pre' post' : List Char) (c' : Char),
        src.chars.toList = pre' ++ bodyText o a b ++ c' :: post' → ExprFollow c' →
        ∃ n, RunSeg src pre'.length (pre'.length + (bodyText o a b).length) n
          (bodyKinds o a b) := by
      intro pre' post' c' h' hc'
      unfold bodyText at h' ⊢
      unfold bodyKinds
      cases hr : isRot o
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        obtain ⟨d, r, hS, hd1, hd2⟩ := binSpell_head hr
        obtain ⟨e0, r0, hB, he⟩ := ltext_head b (binLvl o + 1)
        obtain ⟨n1, s1⟩ := seg_ltree a (binLvl o) (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: ltext (binLvl o + 1) b ++ c' :: post')
          (c := ' ') (by rw [h']; simp) (.inl rfl)
        have s2 := seg_space (src := src) (pre := pre' ++ ltext (binLvl o) a)
          (post := r ++ ' ' :: ltext (binLvl o + 1) b ++ c' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ ltext (binLvl o) a ++ [' '])
          (post := ltext (binLvl o + 1) b ++ c' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ ltext (binLvl o) a ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ c' :: post') (d := e0) (by rw [h', hB]; simp) (head_ne he).1
          (head_ne he).2
        obtain ⟨n5, s5⟩ := seg_ltree b (binLvl o + 1) (src := src)
          (pre := pre' ++ ltext (binLvl o) a ++ [' '] ++ (binSpell o).toList ++ [' '])
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
          (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl
          (by simp; omega) rfl (by simp)⟩
      · simp only [hr, ↓reduceIte] at h' ⊢
        obtain ⟨e0, r0, hB, he⟩ := ltext_head b 2
        obtain ⟨x, hx, -⟩ := rotName_toList (o := o)
        obtain ⟨n1, s1⟩ := seg_ltree a 13 (src := src) (pre := pre')
          (post := (rotName o).toList ++ '(' :: ltext 2 b ++ ')' :: c' :: post')
          (c := '.') (by rw [h']; simp) (.inr (.inr (.inl rfl)))
        have s2 := seg_dot (src := src) (pre := pre' ++ ltext 13 a)
          (post := ['o', 't', x] ++ '(' :: ltext 2 b ++ ')' :: c' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ ltext 13 a ++ ['.'])
          (post := ltext 2 b ++ ')' :: c' :: post') o (by rw [h']; simp)
        have s4 := seg_lparen (src := src)
          (pre := pre' ++ ltext 13 a ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: c' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_ltree b 2 (src := src)
          (pre := pre' ++ ltext 13 a ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := c' :: post') (c := ')') (by rw [h']; simp) (.inr (.inl rfl))
        have s6 := seg_rparen (src := src)
          (pre := pre' ++ ltext 13 a ++ ['.'] ++ (rotName o).toList ++ ['('] ++ ltext 2 b)
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp))
          s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
          (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    rw [ltext_bin] at h ⊢
    rw [kinds_bin]
    by_cases hp : binLvl o < p
    · simp only [hp, ↓reduceIte] at h ⊢
      obtain ⟨d, r, hBt, hd⟩ := bodyText_head o a b
      have s1 := seg_lparen (src := src) (pre := pre) (post := r ++ ')' :: c :: post) (d := d)
        (by rw [h, hBt]; simp) hd
      obtain ⟨n2, s2⟩ := hbody (pre ++ ['(']) (c :: post) ')' (by rw [h]; simp)
        (.inr (.inl rfl))
      have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ bodyText o a b) (post := post)
        (c := c) (by rw [h]; simp) hc
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp, ↓reduceIte] at h ⊢
      exact hbody pre post c h hc

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree
