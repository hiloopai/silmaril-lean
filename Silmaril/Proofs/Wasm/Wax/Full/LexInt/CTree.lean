module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs

@[expose] public section

/-! # Proofs: lex an operator tree with constant leaves

`seg_ctree` follows `OpTree.seg_opTree`. The new cases are:

* a constant leaf, which is `Lit.seg_leaf`, with `CTreeFollow` giving `LeafFollow`;
* a constant rotation receiver followed by `.` (`seg_recv`): `(`, `Lit.seg_signed` before `)`,
  and `)` at `i32`; `Lit.seg_leaf` at postfix level at `i64`;
* a non-constant receiver is a parameter or a parenthesized or rotation node, so it never ends in
  a literal digit (`endsDigit_recv`).

A subtree now starts with `x`, `(`, `-` or a digit (`text_head`). Each of these may follow `(`
or a space (`seg_lparen_head`, `head_ne`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
  (seg_fixed seg_rparen seg_space seg_op seg_dot seg_rotName binSpell_head rotName_toList
    localName_toList)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit (seg_signed seg_lparen_signed digits_cons
  identShort_paren)

/-- The scalars a rendered subtree can start with. -/
def HeadC (d : Char) : Prop := d = 'x' ∨ d = '(' ∨ d = '-' ∨ isDigit d = true

theorem head_ne {d : Char} (h : HeadC d) : d ≠ ' ' ∧ d ≠ '\t' ∧ d ≠ '\\' := by
  rcases h with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

theorem signedChars_head {w : Nat} (b : BitVec w) :
    ∃ d r, signedChars b = d :: r ∧ HeadC d := by
  obtain ⟨d0, ds, hdd, hd0⟩ := digits_cons b
  unfold signedChars
  cases litNeg b
  · exact ⟨d0, ds, by simp [hdd], .inr (.inr (.inr hd0))⟩
  · exact ⟨'-', _, rfl, .inr (.inr (.inl rfl))⟩

theorem leafText_head : ∀ (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width),
    ∃ d r, leafText t p b = d :: r ∧ HeadC d
  | .i32, p, b => by
    show ∃ d r, (if leafParen .i32 p b then '(' :: (signedChars b ++ [')']) else signedChars b) =
      d :: r ∧ HeadC d
    split
    · exact ⟨'(', _, rfl, .inr (.inl rfl)⟩
    · exact signedChars_head b
  | .i64, _, _ => ⟨'(', _, rfl, .inr (.inl rfl)⟩

theorem text_head {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t) (p : Nat),
    ∃ d r, c.text p = d :: r ∧ HeadC d
  | .param k, _ => by
    obtain ⟨d, hd, -⟩ := localName_toList k
    exact ⟨'x', ['_', d], by simp only [CTree.text, hd], .inl rfl⟩
  | .lit b, p => leafText_head t p b
  | .bin o a b, p => by
    simp only [CTree.text]
    split
    · exact ⟨'(', _, rfl, .inr (.inl rfl)⟩
    · split
      · split
        · rename_i c _
          cases t <;> exact ⟨'(', _, rfl, .inr (.inl rfl)⟩
        · obtain ⟨d, r, h, hd⟩ := text_head a Render.pPostfix
          exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := text_head a (binLvl o)
        exact ⟨d, _, by rw [h]; rfl, hd⟩

/-! ## One-token and receiver segments -/

section Tokens

variable {src : LexSource} {pre post : List Char}

theorem seg_lparen_head {d : Char} (h : src.chars.toList = pre ++ ['('] ++ d :: post)
    (hd : HeadC d) : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hd with rfl | rfl | rfl | hd
  · exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · have hbs : d ≠ '\\' := by rintro rfl; exact absurd hd (by decide)
    exact seg_fixed (s := "(") (t := .lparen) (c0 := '(') (rest := []) (by decide) (by decide) h
      (by decide) (by simpa using hbs) (noLonger_digit hd) (identShort_paren d) (by simp)

/-- **A constant receiver** followed by `.`. -/
theorem seg_recv : ∀ (t : Silmaril.Wasm.IntType) (b : BitVec t.width),
    src.chars.toList = pre ++ recvText t b ++ '.' :: post →
    ∃ n, RunSeg src pre.length (pre.length + (recvText t b).length) n (recvKinds t b)
  | .i32, b, h => by
    have h' : src.chars.toList = pre ++ ['('] ++ signedChars b ++ ')' :: '.' :: post := by
      rw [h]; simp [recvText]
    have s1 := seg_lparen_signed (src := src) (pre := pre) b (X := ')' :: '.' :: post)
      (by rw [h'])
    have s2 := seg_signed (src := src) (pre := pre ++ ['(']) (post := '.' :: post) b (c := ')')
      (by rw [h']) (by decide)
    have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ signedChars b) (post := post)
      (c := '.') (by rw [h']; simp) (.inr (.inr (.inl rfl)))
    exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
      (by simp [recvText]; omega) rfl (by simp [recvKinds])⟩
  | .i64, b, h => Lit.seg_leaf .i64 Render.pPostfix b h ⟨.inr (.inr (.inl rfl)), fun _ => rfl⟩

end Tokens

/-! ## The tree -/

/-- The receiver text of a rotation over `a`. -/
def recvTextOf {t : Silmaril.Wasm.IntType} (a : CTree t) : List Char :=
  match a.lit? with
  | some c => recvText t c
  | none => a.text Render.pPostfix

/-- The receiver kinds of a rotation over `a`. -/
def recvKindsOf {t : Silmaril.Wasm.IntType} (a : CTree t) : List Token :=
  match a.lit? with
  | some c => recvKinds t c
  | none => ctreeKinds Render.pPostfix a

/-- The text of a node without its parentheses. -/
def bodyText {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : CTree t) :
    List Char :=
  if isRot o then recvTextOf a ++ '.' :: (rotName o).toList ++ '(' :: b.text Render.pAssign ++ [')']
  else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)

/-- The kinds of a node without its parentheses. -/
def bodyKinds {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : CTree t) :
    List Token :=
  if isRot o then
    recvKindsOf a ++ [.dot, .ident (rotName o), .lparen] ++ ctreeKinds Render.pAssign b ++ [.rparen]
  else ctreeKinds (binLvl o) a ++ binTok o :: ctreeKinds (binLvl o + 1) b

theorem text_bin {t : Silmaril.Wasm.IntType} (p : Nat) (o : Silmaril.Wasm.IntBinOp)
    (a b : CTree t) : (CTree.bin o a b).text p =
      if binLvl o < p then '(' :: (bodyText o a b ++ [')']) else bodyText o a b := rfl

theorem kinds_bin {t : Silmaril.Wasm.IntType} (p : Nat) (o : Silmaril.Wasm.IntBinOp)
    (a b : CTree t) : ctreeKinds p (CTree.bin o a b) =
      if binLvl o < p then .lparen :: (bodyKinds o a b ++ [.rparen]) else bodyKinds o a b := rfl

theorem rot_of_lvl {o : Silmaril.Wasm.IntBinOp} (h : ¬ binLvl o < 13) : isRot o = true := by
  cases o <;> simp_all [binLvl, isRot]

theorem endsDigit_recv {t : Silmaril.Wasm.IntType} (a : CTree t) (h : a.lit? = none) :
    ctreeEndsDigit Render.pPostfix a = false := by
  cases a with
  | param => rfl
  | lit => simp [CTree.lit?] at h
  | bin o _ _ =>
    simp only [ctreeEndsDigit, Render.pPostfix]
    by_cases hl : binLvl o < 13
    · simp [hl]
    · simp [hl, rot_of_lvl hl]

theorem bodyText_head {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : CTree t) :
    ∃ d r, bodyText o a b = d :: r ∧ HeadC d := by
  have := text_head (CTree.bin o a b) 0
  rw [text_bin] at this
  simpa using this

/-- **The constant tree:** production `Lex.run` reads `c.text p` as `ctreeKinds p c`, at any
scalar index, before a `CTreeFollow` scalar. -/
theorem seg_ctree {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t) (p : Nat) {src : LexSource}
    {pre post : List Char} {ch : Char}, src.chars.toList = pre ++ c.text p ++ ch :: post →
    CTreeFollow p c ch →
    ∃ n, RunSeg src pre.length (pre.length + (c.text p).length) n (ctreeKinds p c)
  | .param k, _, _, _, _, _, h, hc => ⟨1, OpTree.seg_leaf k h hc.1⟩
  | .lit b, p, _, _, _, _, h, hc => Lit.seg_leaf t p b h ⟨hc.1, fun e => by
      have := hc.2 e
      simpa [ctreeEndsDigit] using this⟩
  | .bin o a b, p, src, pre, post, ch, h, hc => by
    have hbody : ∀ (pre' post' : List Char) (ch' : Char),
        src.chars.toList = pre' ++ bodyText o a b ++ ch' :: post' → ExprFollow ch' →
        (ch' = '.' → isRot o = false → ctreeEndsDigit (binLvl o + 1) b = false) →
        ∃ n, RunSeg src pre'.length (pre'.length + (bodyText o a b).length) n
          (bodyKinds o a b) := by
      intro pre' post' ch' h' hc' hd'
      unfold bodyText at h' ⊢
      unfold bodyKinds
      cases hr : isRot o
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        obtain ⟨d, r, hS, hd1, hd2⟩ := binSpell_head hr
        obtain ⟨e0, r0, hB, he⟩ := text_head b (binLvl o + 1)
        obtain ⟨n1, s1⟩ := seg_ctree a (binLvl o) (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1) ++ ch' :: post')
          (ch := ' ') (by rw [h']; simp) ⟨.inl rfl, fun e => absurd e (by decide)⟩
        have s2 := seg_space (src := src) (pre := pre' ++ a.text (binLvl o))
          (post := r ++ ' ' :: b.text (binLvl o + 1) ++ ch' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ a.text (binLvl o) ++ [' '])
          (post := b.text (binLvl o + 1) ++ ch' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ a.text (binLvl o) ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ ch' :: post') (d := e0) (by rw [h', hB]; simp) (head_ne he).1
          (head_ne he).2.1
        obtain ⟨n5, s5⟩ := seg_ctree b (binLvl o + 1) (src := src)
          (pre := pre' ++ a.text (binLvl o) ++ [' '] ++ (binSpell o).toList ++ [' '])
          (post := post') (ch := ch') (by rw [h']; simp) ⟨hc', fun e => hd' e hr⟩
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
          (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl
          (by simp; omega) rfl (by simp)⟩
      · simp only [hr, ↓reduceIte] at h' ⊢
        obtain ⟨e0, r0, hB, he⟩ := text_head b Render.pAssign
        obtain ⟨x, hx, -⟩ := rotName_toList (o := o)
        obtain ⟨n1, s1⟩ : ∃ n, RunSeg src pre'.length (pre'.length + (recvTextOf a).length) n
            (recvKindsOf a) := by
          unfold recvTextOf recvKindsOf
          cases hl : a.lit? with
          | some cst =>
            simp only
            exact seg_recv (src := src) (pre := pre')
              (post := (rotName o).toList ++ '(' :: b.text Render.pAssign ++ ')' :: ch' :: post')
              t cst (by rw [h']; unfold recvTextOf; rw [hl]; simp)
          | none =>
            simp only
            exact seg_ctree a Render.pPostfix (src := src) (pre := pre')
              (post := (rotName o).toList ++ '(' :: b.text Render.pAssign ++ ')' :: ch' :: post')
              (ch := '.') (by rw [h']; unfold recvTextOf; rw [hl]; simp)
              ⟨.inr (.inr (.inl rfl)), fun _ => endsDigit_recv a hl⟩
        have s2 := seg_dot (src := src) (pre := pre' ++ recvTextOf a)
          (post := ['o', 't', x] ++ '(' :: b.text Render.pAssign ++ ')' :: ch' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ recvTextOf a ++ ['.'])
          (post := b.text Render.pAssign ++ ')' :: ch' :: post') o (by rw [h']; simp)
        have s4 := seg_lparen_head (src := src)
          (pre := pre' ++ recvTextOf a ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: ch' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_ctree b Render.pAssign (src := src)
          (pre := pre' ++ recvTextOf a ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := ch' :: post') (ch := ')') (by rw [h']; simp)
          ⟨.inr (.inl rfl), fun e => absurd e (by decide)⟩
        have s6 := seg_rparen (src := src)
          (pre := pre' ++ recvTextOf a ++ ['.'] ++ (rotName o).toList ++ ['('] ++
            b.text Render.pAssign)
          (post := post') (c := ch') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp))
          s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
          (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    rw [text_bin] at h ⊢
    rw [kinds_bin]
    by_cases hp : binLvl o < p
    · simp only [hp, ↓reduceIte] at h ⊢
      obtain ⟨d, r, hBt, hd⟩ := bodyText_head o a b
      have s1 := seg_lparen_head (src := src) (pre := pre) (post := r ++ ')' :: ch :: post)
        (d := d) (by rw [h, hBt]; simp) hd
      obtain ⟨n2, s2⟩ := hbody (pre ++ ['(']) (ch :: post) ')' (by rw [h]; simp)
        (.inr (.inl rfl)) (fun e => absurd e (by decide))
      have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ bodyText o a b) (post := post)
        (c := ch) (by rw [h]; simp) hc.1
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp, ↓reduceIte] at h ⊢
      refine hbody pre post ch h hc.1 fun e hr => ?_
      have := hc.2 e
      simpa [ctreeEndsDigit, hp, hr] using this

/-! ## Constant-free trees -/

theorem lit?_toC {t : Silmaril.Wasm.IntType} (e : OpTree) : (e.toC : CTree t).lit? = none := by
  cases e <;> rfl

/-- On constant-free trees the token model is `OpTree.kinds`. -/
theorem kinds_toC {t : Silmaril.Wasm.IntType} : ∀ (e : OpTree) (p : Nat),
    ctreeKinds p (e.toC : CTree t) = e.kinds p
  | .param _, _ => rfl
  | .bin o a b, p => by
    have ha := kinds_toC (t := t) a
    have hb := kinds_toC (t := t) b
    simp only [OpTree.toC, ctreeKinds, lit?_toC, ha, hb, OpTree.kinds, Render.pPostfix,
      Render.pAssign]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree
