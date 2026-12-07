module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call

@[expose] public section

/-! # Proofs: lex a constant tree with direct calls

`seg_ktree` follows `LexInt.CTree.seg_ctree`, by induction over the tree, reusing its token
segments. The new cases:
* a direct call `f_j(a, b)`: the name before `(` (`LexInt.Call.name_seg`), `(` before the first
  argument, the first argument before `,` (the induction), `, ` (`LexInt.Call.seg_comma`), the
  second argument before `)` (the induction), then `)`;
* the follower `,`, after an argument. `seg_rparenK` is `OpTree.seg_rparen` or `Call.seg_rp`;
  `seg_paramK` is `OpTree.seg_leaf` or `Call.name_seg`; `seg_leafK` is `Lit.seg_leaf`, or
  the same pieces (`Lit.seg_signed` with `IntStop ','`) before `,`.
A subtree now starts with `x`, `f`, `(`, `-` or a digit (`HeadK`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps Silmaril.Proofs.Wasm.Wax.Full.LexInt.ConstLex
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
  (seg_fixed seg_rparen seg_space seg_op seg_dot seg_rotName binSpell_head rotName_toList
    localName_toList)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit (seg_signed seg_lparen_signed)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg (sfixed sident sspaces)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree
  (HeadC head_ne leafText_head seg_lparen_head seg_recv rot_of_lvl)
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
  (funcName_toList localName_toList' name_seg seg_lp seg_rp seg_comma)

/-- The scalars a rendered subtree can start with. -/
def HeadK (d : Char) : Prop := HeadC d ∨ d = 'f'

theorem headK_ne {d : Char} (h : HeadK d) : d ≠ ' ' ∧ d ≠ '\t' ∧ d ≠ '\\' := by
  rcases h with h | rfl
  · exact head_ne h
  · decide

theorem text_head {t : Silmaril.Wasm.IntType} : ∀ (c : KTree t) (p : Nat),
    ∃ d r, c.text p = d :: r ∧ HeadK d
  | .param k, _ => by
    obtain ⟨d, hd, -⟩ := localName_toList k
    exact ⟨'x', ['_', d], by simp only [KTree.text, hd], .inl (.inl rfl)⟩
  | .lit b, p => by
    obtain ⟨d, r, h, hd⟩ := leafText_head t p b
    exact ⟨d, r, h, .inl hd⟩
  | .bin o a b, p => by
    simp only [KTree.text]
    split
    · exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
    · split
      · split
        · rename_i c _
          cases t <;> exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
        · obtain ⟨d, r, h, hd⟩ := text_head a Render.pPostfix
          exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := text_head a (binLvl o)
        exact ⟨d, _, by rw [h]; rfl, hd⟩
  | .call j a b, p => by
    simp only [KTree.text]
    split
    · exact ⟨'(', _, rfl, .inl (.inr (.inl rfl))⟩
    · exact ⟨'f', _, by rw [funcName_toList]; rfl, .inr rfl⟩

section Tokens

variable {src : LexSource} {pre post : List Char}

theorem seg_lparenK {d : Char} (h : src.chars.toList = pre ++ ['('] ++ d :: post)
    (hd : HeadK d) : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hd with hd | rfl
  · exact seg_lparen_head h hd
  · exact seg_lp (Or.inr (Or.inl rfl)) h

theorem seg_rparenK {c : Char} (h : src.chars.toList = pre ++ [')'] ++ c :: post)
    (hc : ExprFollow c ∨ c = ',') : RunSeg src pre.length (pre.length + 1) 1 [.rparen] := by
  rcases hc with hc | rfl
  · exact seg_rparen h hc
  · exact seg_rp (Or.inr (Or.inr (Or.inl rfl))) h

theorem seg_paramK (k : Fin 2) {c : Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.localName k.val).toList ++ c :: post)
    (hc : ExprFollow c ∨ c = ',') :
    RunSeg src pre.length (pre.length + (Decompile.Convert.localName k.val).toList.length) 1
      [.ident (Decompile.Convert.localName k.val)] := by
  rcases hc with hc | rfl
  · exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_leaf k h hc
  · exact name_seg (localName_toList' k.val) (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      h

/-- A constant leaf before `,`: `Lit.seg_leaf`'s pieces, with `)` before `,`. -/
theorem seg_leaf_comma : ∀ (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width),
    src.chars.toList = pre ++ leafText t p b ++ ',' :: post →
    ∃ n, RunSeg src pre.length (pre.length + (leafText t p b).length) n (leafKinds t p b)
  | .i32, p, b, h => by
    unfold leafText leafKinds at *
    cases hpar : leafParen .i32 p b
    · simp only [hpar, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ⟨_, seg_signed b h (by decide)⟩
    · simp only [hpar, ↓reduceIte] at h ⊢
      have s1 := seg_lparen_signed (src := src) (pre := pre) b (X := ')' :: ',' :: post)
        (by rw [h]; simp)
      have s2 := seg_signed (src := src) (pre := pre ++ ['(']) (post := ',' :: post) b (c := ')')
        (by rw [h]; simp) (by decide)
      have s3 := seg_rparenK (src := src) (pre := pre ++ ['('] ++ signedChars b) (post := post)
        (c := ',') (by rw [h]; simp) (Or.inr rfl)
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
  | .i64, p, b, h => by
    unfold leafText leafKinds at *
    have s1 := seg_lparen_signed (src := src) (pre := pre) b
      (X := " : i64)".toList ++ ',' :: post) (by rw [h]; simp)
    have s2 := seg_signed (src := src) (pre := pre ++ ['(']) (post := ":".toList ++
      " i64)".toList ++ ',' :: post) b (c := ' ') (by rw [h]; simp) (by decide)
    have hW : src.chars.toList = (pre ++ ['('] ++ signedChars b) ++ " : i64)".toList ++
        ',' :: post := by rw [h]; simp
    have t1 := sspaces hW 0 1 (c := ':') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t2 := sfixed hW 1 1 (s := ":") (t := .colon) (c0 := ':') (rest := []) (c := ' ')
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have t3 := sspaces hW 2 1 (c := 'i') (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have t4 := sident hW 3 3 "i64" (c0 := 'i') (rest := ['6', '4']) (c := ')') (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have s3 := seg_rparenK (src := src) (pre := pre ++ ['('] ++ signedChars b ++ " : i64".toList)
      (post := post) (c := ',') (by rw [h]; simp) (Or.inr rfl)
    exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2
      (by simp)) t1 (by simp; omega)) t2 (by simp)) t3 (by simp)) t4 (by simp)) s3
      (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩

theorem seg_leafK (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) {c : Char}
    (h : src.chars.toList = pre ++ leafText t p b ++ c :: post)
    (hc : (ExprFollow c ∨ c = ',') ∧ (c = '.' → leafParen t p b = true)) :
    ∃ n, RunSeg src pre.length (pre.length + (leafText t p b).length) n (leafKinds t p b) := by
  rcases hc with ⟨hc | rfl, hd⟩
  · exact Silmaril.Proofs.Wasm.Wax.Full.LexInt.Lit.seg_leaf t p b h ⟨hc, hd⟩
  · exact seg_leaf_comma t p b h

end Tokens

/-! ## The tree -/

/-- The receiver text of a rotation over `a`. -/
def recvTextOf {t : Silmaril.Wasm.IntType} (a : KTree t) : List Char :=
  match a.lit? with
  | some c => recvText t c
  | none => a.text Render.pPostfix

/-- The receiver kinds of a rotation over `a`. -/
def recvKindsOf {t : Silmaril.Wasm.IntType} (a : KTree t) : List Token :=
  match a.lit? with
  | some c => recvKinds t c
  | none => ktreeKinds Render.pPostfix a

/-- The text of an operator node without its parentheses. -/
def bodyText {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) :
    List Char :=
  if isRot o then
    recvTextOf a ++ '.' :: (rotName o).toList ++ '(' :: b.text Render.pAssign ++ [')']
  else a.text (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1)

/-- The kinds of an operator node without its parentheses. -/
def bodyKinds {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) :
    List Token :=
  if isRot o then
    recvKindsOf a ++ [.dot, .ident (rotName o), .lparen] ++ ktreeKinds Render.pAssign b ++
      [.rparen]
  else ktreeKinds (binLvl o) a ++ binTok o :: ktreeKinds (binLvl o + 1) b

/-- The text of a call without its parentheses. -/
def callText {t : Silmaril.Wasm.IntType} (j : Nat) (a b : KTree t) : List Char :=
  (Decompile.Convert.funcName j).toList ++
    '(' :: (a.text Render.pAssign ++ ',' :: ' ' :: b.text Render.pAssign ++ [')'])

/-- The kinds of a call without its parentheses. -/
def callKinds {t : Silmaril.Wasm.IntType} (j : Nat) (a b : KTree t) : List Token :=
  .ident (Decompile.Convert.funcName j) :: .lparen ::
    (ktreeKinds Render.pAssign a ++ .comma :: ktreeKinds Render.pAssign b ++ [.rparen])

theorem text_bin {t : Silmaril.Wasm.IntType} (p : Nat) (o : Silmaril.Wasm.IntBinOp)
    (a b : KTree t) : (KTree.bin o a b).text p =
      if binLvl o < p then '(' :: (bodyText o a b ++ [')']) else bodyText o a b := rfl

theorem kinds_bin {t : Silmaril.Wasm.IntType} (p : Nat) (o : Silmaril.Wasm.IntBinOp)
    (a b : KTree t) : ktreeKinds p (KTree.bin o a b) =
      if binLvl o < p then .lparen :: (bodyKinds o a b ++ [.rparen]) else bodyKinds o a b := rfl

theorem text_call {t : Silmaril.Wasm.IntType} (p j : Nat) (a b : KTree t) :
    (KTree.call j a b).text p =
      if Render.pPostfix < p then '(' :: (callText j a b ++ [')']) else callText j a b := rfl

theorem kinds_call {t : Silmaril.Wasm.IntType} (p j : Nat) (a b : KTree t) :
    ktreeKinds p (KTree.call j a b) =
      if Render.pPostfix < p then .lparen :: (callKinds j a b ++ [.rparen])
      else callKinds j a b := rfl

theorem endsDigit_recv {t : Silmaril.Wasm.IntType} (a : KTree t) (h : a.lit? = none) :
    ktreeEndsDigit Render.pPostfix a = false := by
  cases a with
  | param => rfl
  | lit => simp [KTree.lit?] at h
  | bin o _ _ =>
    simp only [ktreeEndsDigit, Render.pPostfix]
    by_cases hl : binLvl o < 13
    · simp [hl]
    · simp [hl, rot_of_lvl hl]
  | call => rfl

theorem bodyText_head {t : Silmaril.Wasm.IntType} (o : Silmaril.Wasm.IntBinOp) (a b : KTree t) :
    ∃ d r, bodyText o a b = d :: r ∧ HeadK d := by
  have := text_head (KTree.bin o a b) 0
  rw [text_bin] at this
  simpa using this

/-- **The tree:** production `Lex.run` reads `c.text p` as `ktreeKinds p c`, at any scalar index,
before a `KTreeFollow` scalar. -/
theorem seg_ktree {t : Silmaril.Wasm.IntType} : ∀ (c : KTree t) (p : Nat) {src : LexSource}
    {pre post : List Char} {ch : Char}, src.chars.toList = pre ++ c.text p ++ ch :: post →
    KTreeFollow p c ch →
    ∃ n, RunSeg src pre.length (pre.length + (c.text p).length) n (ktreeKinds p c)
  | .param k, _, _, _, _, _, h, hc => ⟨1, seg_paramK k h hc.1⟩
  | .lit b, p, _, _, _, _, h, hc => seg_leafK t p b h ⟨hc.1, fun e => by
      have := hc.2 e
      simpa [ktreeEndsDigit] using this⟩
  | .call j a b, p, src, pre, post, ch, h, hc => by
    have hcall : ∀ (pre' post' : List Char) (ch' : Char),
        src.chars.toList = pre' ++ callText j a b ++ ch' :: post' →
        (ExprFollow ch' ∨ ch' = ',') →
        ∃ n, RunSeg src pre'.length (pre'.length + (callText j a b).length) n
          (callKinds j a b) := by
      intro pre' post' ch' h' hc'
      unfold callText at h' ⊢
      unfold callKinds
      obtain ⟨da, ra, hA, hda⟩ := text_head a Render.pAssign
      obtain ⟨db, rb, hB, hdb⟩ := text_head b Render.pAssign
      have s1 := name_seg (src := src) (pre := pre')
        (post := a.text Render.pAssign ++ ',' :: ' ' :: b.text Render.pAssign ++ ')' :: ch' ::
          post') (funcName_toList j) (Or.inl rfl) (Or.inl rfl) (by rw [h']; simp)
      have s2 := seg_lparenK (src := src) (pre := pre' ++ (Decompile.Convert.funcName j).toList)
        (post := ra ++ ',' :: ' ' :: b.text Render.pAssign ++ ')' :: ch' :: post') (d := da)
        (by rw [h', hA]; simp) hda
      obtain ⟨n3, s3⟩ := seg_ktree a Render.pAssign (src := src)
        (pre := pre' ++ (Decompile.Convert.funcName j).toList ++ ['('])
        (post := ' ' :: b.text Render.pAssign ++ ')' :: ch' :: post') (ch := ',')
        (by rw [h']; simp) ⟨.inr rfl, fun e => absurd e (by decide)⟩
      have s4 := seg_comma (src := src)
        (pre := pre' ++ (Decompile.Convert.funcName j).toList ++ ['('] ++ a.text Render.pAssign)
        (post := b.text Render.pAssign ++ ')' :: ch' :: post') (by rw [h']; simp)
      have s5 := seg_space (src := src)
        (pre := pre' ++ (Decompile.Convert.funcName j).toList ++ ['('] ++ a.text Render.pAssign ++
          [','])
        (post := rb ++ ')' :: ch' :: post') (d := db) (by rw [h', hB]; simp) (headK_ne hdb).1
        (headK_ne hdb).2.1
      obtain ⟨n6, s6⟩ := seg_ktree b Render.pAssign (src := src)
        (pre := pre' ++ (Decompile.Convert.funcName j).toList ++ ['('] ++ a.text Render.pAssign ++
          [',', ' '])
        (post := ch' :: post') (ch := ')') (by rw [h']; simp)
        ⟨.inl (.inr (.inl rfl)), fun e => absurd e (by decide)⟩
      have s7 := seg_rparenK (src := src)
        (pre := pre' ++ (Decompile.Convert.funcName j).toList ++ ['('] ++ a.text Render.pAssign ++
          [',', ' '] ++ b.text Render.pAssign)
        (post := post') (c := ch') (by rw [h']; simp) hc'
      exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2
        (by simp)) s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
        (by simp; omega)) s7 (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    rw [text_call] at h ⊢
    rw [kinds_call]
    by_cases hp : Render.pPostfix < p
    · simp only [hp, ↓reduceIte] at h ⊢
      have s1 := seg_lp (src := src) (pre := pre) (d := 'f') (Or.inr (Or.inl rfl))
        (post := (callText j a b).tail ++ ')' :: ch :: post)
        (by rw [h]; unfold callText; rw [funcName_toList]; simp)
      obtain ⟨n2, s2⟩ := hcall (pre ++ ['(']) (ch :: post) ')' (by rw [h]; simp)
        (.inl (.inr (.inl rfl)))
      have s3 := seg_rparenK (src := src) (pre := pre ++ ['('] ++ callText j a b) (post := post)
        (c := ch) (by rw [h]; simp) hc.1
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp, ↓reduceIte] at h ⊢
      exact hcall pre post ch h hc.1
  | .bin o a b, p, src, pre, post, ch, h, hc => by
    have hbody : ∀ (pre' post' : List Char) (ch' : Char),
        src.chars.toList = pre' ++ bodyText o a b ++ ch' :: post' →
        (ExprFollow ch' ∨ ch' = ',') →
        (ch' = '.' → isRot o = false → ktreeEndsDigit (binLvl o + 1) b = false) →
        ∃ n, RunSeg src pre'.length (pre'.length + (bodyText o a b).length) n
          (bodyKinds o a b) := by
      intro pre' post' ch' h' hc' hd'
      unfold bodyText at h' ⊢
      unfold bodyKinds
      cases hr : isRot o
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        obtain ⟨d, r, hS, hd1, hd2⟩ := binSpell_head hr
        obtain ⟨e0, r0, hB, he⟩ := text_head b (binLvl o + 1)
        obtain ⟨n1, s1⟩ := seg_ktree a (binLvl o) (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: b.text (binLvl o + 1) ++ ch' :: post')
          (ch := ' ') (by rw [h']; simp) ⟨.inl (.inl rfl), fun e => absurd e (by decide)⟩
        have s2 := seg_space (src := src) (pre := pre' ++ a.text (binLvl o))
          (post := r ++ ' ' :: b.text (binLvl o + 1) ++ ch' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ a.text (binLvl o) ++ [' '])
          (post := b.text (binLvl o + 1) ++ ch' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ a.text (binLvl o) ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ ch' :: post') (d := e0) (by rw [h', hB]; simp) (headK_ne he).1
          (headK_ne he).2.1
        obtain ⟨n5, s5⟩ := seg_ktree b (binLvl o + 1) (src := src)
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
            exact seg_ktree a Render.pPostfix (src := src) (pre := pre')
              (post := (rotName o).toList ++ '(' :: b.text Render.pAssign ++ ')' :: ch' :: post')
              (ch := '.') (by rw [h']; unfold recvTextOf; rw [hl]; simp)
              ⟨.inl (.inr (.inr (.inl rfl))), fun _ => endsDigit_recv a hl⟩
        have s2 := seg_dot (src := src) (pre := pre' ++ recvTextOf a)
          (post := ['o', 't', x] ++ '(' :: b.text Render.pAssign ++ ')' :: ch' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ recvTextOf a ++ ['.'])
          (post := b.text Render.pAssign ++ ')' :: ch' :: post') o (by rw [h']; simp)
        have s4 := seg_lparenK (src := src)
          (pre := pre' ++ recvTextOf a ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: ch' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_ktree b Render.pAssign (src := src)
          (pre := pre' ++ recvTextOf a ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := ch' :: post') (ch := ')') (by rw [h']; simp)
          ⟨.inl (.inr (.inl rfl)), fun e => absurd e (by decide)⟩
        have s6 := seg_rparenK (src := src)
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
      have s1 := seg_lparenK (src := src) (pre := pre) (post := r ++ ')' :: ch :: post)
        (d := d) (by rw [h, hBt]; simp) hd
      obtain ⟨n2, s2⟩ := hbody (pre ++ ['(']) (ch :: post) ')' (by rw [h]; simp)
        (.inl (.inr (.inl rfl))) (fun e => absurd e (by decide))
      have s3 := seg_rparenK (src := src) (pre := pre ++ ['('] ++ bodyText o a b) (post := post)
        (c := ch) (by rw [h]; simp) hc.1
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp, ↓reduceIte] at h ⊢
      refine hbody pre post ch h hc.1 fun e hr => ?_
      have := hc.2 e
      simpa [ktreeEndsDigit, hp, hr] using this

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex
