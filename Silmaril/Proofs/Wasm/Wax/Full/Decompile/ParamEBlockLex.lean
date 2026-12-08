module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamEBlock
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule

@[expose] public section

/-! # Proofs: lex the block subprofile's text

`seg_b`: production `Lex.run` reads `e.text t n p` as `e.kinds t p`, at any scalar index and any
indentation `n ≥ 1`, before any `ExprFollow` scalar. A block's newline and indentation are
skipped by the production whitespace steps. The operator, parenthesis, space and leaf steps are
reused from `LexInt.OpTree` (read-only). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree (seg_fixed seg_space seg_rparen seg_leaf seg_op
  binSpell_head seg_dot seg_rotName rotName_toList)

/-- The text's first scalar. -/
def BHead (d : Char) : Prop := d = 'x' ∨ d = '(' ∨ d = 'd'

theorem bhead_ne {d : Char} (hd : BHead d) : d ≠ ' ' ∧ d ≠ '\t' := by
  rcases hd with rfl | rfl | rfl <;> decide

/-- The text of a node without its parentheses. -/
def btBody (t : IntType) (n : Nat) (o : IntBinOp) (a b : BTree) : List Char :=
  if isRot o then a.text t n 13 ++ '.' :: (rotName o).toList ++ '(' :: b.text t n 2 ++ [')']
  else a.text t n (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text t n (binLvl o + 1)

/-- The kinds of a node without its parentheses. -/
def bkBody (t : IntType) (o : IntBinOp) (a b : BTree) : List Token :=
  if isRot o then a.kinds t 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds t 2 ++ [.rparen]
  else a.kinds t (binLvl o) ++ binTok o :: b.kinds t (binLvl o + 1)

theorem text_bin (t : IntType) (n p : Nat) (o : IntBinOp) (a b : BTree) :
    (BTree.bin o a b).text t n p =
      if binLvl o < p then '(' :: (btBody t n o a b ++ [')']) else btBody t n o a b := rfl

theorem kinds_bin (t : IntType) (p : Nat) (o : IntBinOp) (a b : BTree) :
    (BTree.bin o a b).kinds t p =
      if binLvl o < p then .lparen :: (bkBody t o a b ++ [.rparen]) else bkBody t o a b := rfl

theorem text_head (t : IntType) (n : Nat) : ∀ (e : BTree) (p : Nat),
    ∃ d r, e.text t n p = d :: r ∧ BHead d
  | .local k, _ => ⟨'x', '_' :: (toString k.val).toList, by
      simp only [BTree.text, Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call.localName_toList'], .inl rfl⟩
  | .blk _, _ => ⟨'d', _, rfl, .inr (.inr rfl)⟩
  | .bin o a b, p => by
    rw [text_bin]
    split
    · exact ⟨'(', _, rfl, .inr (.inl rfl)⟩
    · unfold btBody
      split
      · obtain ⟨d, r, h, hd⟩ := text_head t n a 13
        exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := text_head t n a (binLvl o)
        exact ⟨d, _, by rw [h]; rfl, hd⟩

theorem btBody_head (t : IntType) (n : Nat) (o : IntBinOp) (a b : BTree) :
    ∃ d r, btBody t n o a b = d :: r ∧ BHead d := by
  unfold btBody
  split
  · obtain ⟨d, r, h, hd⟩ := text_head t n a 13
    exact ⟨d, _, by rw [h]; rfl, hd⟩
  · obtain ⟨d, r, h, hd⟩ := text_head t n a (binLvl o)
    exact ⟨d, _, by rw [h]; rfl, hd⟩

theorem stmtText_head (t : IntType) (n : Nat) (e : BTree) :
    ∃ d r, e.stmtText t n = d :: r ∧ BHead d := by
  unfold BTree.stmtText
  split
  · exact ⟨'(', _, rfl, .inr (.inl rfl)⟩
  · exact text_head t n e 1

theorem binLvl_ge (o : IntBinOp) : 5 ≤ binLvl o := by cases o <;> simp [binLvl]

theorem kinds_low (t : IntType) : ∀ (e : BTree) (p : Nat), p ≤ 5 → e.kinds t p = e.kinds t 0
  | .local _, _, _ => rfl
  | .blk _, _, _ => rfl
  | .bin o a b, p, hp => by
    have h1 : ¬ binLvl o < p := by have := binLvl_ge o; omega
    have h2 : ¬ binLvl o < 0 := by omega
    simp [BTree.kinds, h1, h2]

section Tokens

variable {src : LexSource} {pre post : List Char}

theorem seg_lparen' {d : Char} (h : src.chars.toList = pre ++ ['('] ++ d :: post)
    (hd : BHead d) : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hd with rfl | rfl | rfl <;>
  exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_rbrace {c : Char} (h : src.chars.toList = pre ++ ['}'] ++ c :: post)
    (hc : ExprFollow c) : RunSeg src pre.length (pre.length + 1) 1 [.rbrace] := by
  rcases hc with rfl | rfl | rfl | rfl <;>
  exact seg_fixed (s := "}") (c0 := '}') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_ws {d : Char} (m : Nat) (hm : 0 < m)
    (h : src.chars.toList = pre ++ List.replicate m ' ' ++ d :: post) (hd1 : d ≠ ' ')
    (hd2 : d ≠ '\t') : RunSeg src pre.length (pre.length + m) 1 [] :=
  RunSeg.skip (step_spaces hm h hd1 hd2) (by omega)

theorem seg_nl (h : src.chars.toList = pre ++ ['\n'] ++ post) :
    RunSeg src pre.length (pre.length + 1) 1 [] :=
  RunSeg.skip (step_newline h) (by omega)

end Tokens

theorem tyName_ok (t : IntType) :
    Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.tyNameOk (tyName t) = true := by
  cases t <;> decide

theorem tyName_head (t : IntType) : ∃ y, (tyName t).toList = 'i' :: y := by
  cases t <;> exact ⟨_, rfl⟩

set_option linter.unusedSimpArgs false in
/-- **The tree**: production `Lex.run` reads `e.text t n p` as `e.kinds t p`. -/
theorem seg_b (t : IntType) : ∀ (e : BTree) (n p : Nat), 1 ≤ n →
    ∀ {src : LexSource} {pre post : List Char} {c : Char},
    src.chars.toList = pre ++ e.text t n p ++ c :: post → ExprFollow c →
    ∃ m, RunSeg src pre.length (pre.length + (e.text t n p).length) m (e.kinds t p)
  | .local k, n, p, _, src, pre, post, c, h, hc => ⟨1, by
      have := seg_leaf (src := src) (pre := pre) (post := post) k h hc
      simpa [BTree.text, BTree.kinds] using this⟩
  | .bin o a b, n, p, hn, src, pre, post, c, h, hc => by
    have hbody : ∀ (pre' post' : List Char) (c' : Char),
        src.chars.toList = pre' ++ btBody t n o a b ++ c' :: post' → ExprFollow c' →
        ∃ m, RunSeg src pre'.length (pre'.length + (btBody t n o a b).length) m (bkBody t o a b) := by
      intro pre' post' c' h' hc'
      unfold btBody at h' ⊢
      unfold bkBody
      cases hr : isRot o
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h' ⊢
        obtain ⟨d, r, hS, hd1, hd2⟩ := binSpell_head hr
        obtain ⟨e0, r0, hB, he⟩ := text_head t n b (binLvl o + 1)
        obtain ⟨n1, s1⟩ := seg_b t a n (binLvl o) hn (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: b.text t n (binLvl o + 1) ++ c' :: post')
          (c := ' ') (by rw [h']; simp) (.inl rfl)
        have s2 := seg_space (src := src) (pre := pre' ++ a.text t n (binLvl o))
          (post := r ++ ' ' :: b.text t n (binLvl o + 1) ++ c' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ a.text t n (binLvl o) ++ [' '])
          (post := b.text t n (binLvl o + 1) ++ c' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ a.text t n (binLvl o) ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ c' :: post') (d := e0) (by rw [h', hB]; simp) (bhead_ne he).1
          (bhead_ne he).2
        obtain ⟨n5, s5⟩ := seg_b t b n (binLvl o + 1) hn (src := src)
          (pre := pre' ++ a.text t n (binLvl o) ++ [' '] ++ (binSpell o).toList ++ [' '])
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
          (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl
          (by simp; omega) rfl (by simp)⟩
      · simp only [hr, ↓reduceIte] at h' ⊢
        obtain ⟨e0, r0, hB, he⟩ := text_head t n b 2
        obtain ⟨x, hx, -⟩ := rotName_toList (o := o)
        obtain ⟨n1, s1⟩ := seg_b t a n 13 hn (src := src) (pre := pre')
          (post := (rotName o).toList ++ '(' :: b.text t n 2 ++ ')' :: c' :: post')
          (c := '.') (by rw [h']; simp) (.inr (.inr (.inl rfl)))
        have s2 := seg_dot (src := src) (pre := pre' ++ a.text t n 13)
          (post := ['o', 't', x] ++ '(' :: b.text t n 2 ++ ')' :: c' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ a.text t n 13 ++ ['.'])
          (post := b.text t n 2 ++ ')' :: c' :: post') o (by rw [h']; simp)
        have s4 := seg_lparen' (src := src)
          (pre := pre' ++ a.text t n 13 ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: c' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_b t b n 2 hn (src := src)
          (pre := pre' ++ a.text t n 13 ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := c' :: post') (c := ')') (by rw [h']; simp) (.inr (.inl rfl))
        have s6 := seg_rparen (src := src)
          (pre := pre' ++ a.text t n 13 ++ ['.'] ++ (rotName o).toList ++ ['('] ++ b.text t n 2)
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp))
          s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
          (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    rw [text_bin] at h ⊢
    rw [kinds_bin]
    by_cases hp : binLvl o < p
    · simp only [hp, ↓reduceIte] at h ⊢
      obtain ⟨d, r, hBt, hd⟩ := btBody_head t n o a b
      have s1 := seg_lparen' (src := src) (pre := pre) (d := d)
        (post := r ++ ')' :: c :: post) (by rw [h, hBt]; simp) hd
      obtain ⟨n2, s2⟩ := hbody (pre ++ ['(']) (c :: post) ')' (by rw [h]; simp)
        (.inr (.inl rfl))
      have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ btBody t n o a b) (post := post)
        (c := c) (by rw [h]; simp) hc
      exact ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
        (by simp; omega) rfl (by simp)⟩
    · simp only [hp, ↓reduceIte] at h ⊢
      exact hbody pre post c h hc
  | .blk e, n, p, hn, src, pre, post, c, h, hc => by
    -- the body statement, before its `;`
    have hst : ∀ (pre' post' : List Char),
        src.chars.toList = pre' ++ e.stmtText t (n + 1) ++ ';' :: post' →
        ∃ m, RunSeg src pre'.length (pre'.length + (e.stmtText t (n + 1)).length) m
          (e.stmtKinds t) := by
      intro pre' post' h'
      unfold BTree.stmtText at h' ⊢
      unfold BTree.stmtKinds
      split
      · rename_i hs
        simp only [hs, ↓reduceIte] at h'
        obtain ⟨d, r, hBt, hd⟩ := text_head t (n + 1) e 1
        have s1 := seg_lparen' (src := src) (pre := pre') (d := d)
          (post := r ++ ')' :: ';' :: post') (by rw [h', hBt]; simp) hd
        obtain ⟨n2, s2⟩ := seg_b t e (n + 1) 1 (by omega) (src := src) (pre := pre' ++ ['('])
          (post := ';' :: post') (c := ')') (by rw [h']; simp) (.inr (.inl rfl))
        have s3 := seg_rparen (src := src) (pre := pre' ++ ['('] ++ e.text t (n + 1) 1)
          (post := post') (c := ';') (by rw [h']; simp) (.inr (.inr (.inr rfl)))
        refine ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp [String.length_toList])) s3 (by simp [String.length_toList]; omega)).congr rfl
          (by simp [String.length_toList]; omega) rfl ?_⟩
        simp [kinds_low t e 1 (by omega)]
      · rename_i hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at h'
        obtain ⟨m, hm⟩ := seg_b t e (n + 1) 1 (by omega) h' (.inr (.inr (.inr rfl)))
        exact ⟨m, hm.congr rfl rfl rfl (kinds_low t e 1 (by omega))⟩
    obtain ⟨y, hy⟩ := tyName_head t
    obtain ⟨d, r, hS, hd⟩ := stmtText_head t (n + 1) e
    have hstx : (if e.swb then '(' :: (e.text t (n + 1) 1 ++ [')']) else e.text t (n + 1) 1) =
        e.stmtText t (n + 1) := rfl
    simp only [BTree.text, hstx] at h ⊢
    have hI : ∀ m, bIndent m = List.replicate (4 * m) ' ' := fun _ => rfl
    have h' : src.chars.toList = pre ++ ['d', 'o'] ++ ' ' :: ((tyName t).toList ++ ' ' :: '{' ::
        '\n' :: (bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
          (bIndent n ++ '}' :: c :: post)))) := by
      rw [h]; simp
    have s1 := seg_fixed (src := src) (pre := pre) (s := "do") (t := .do_) (c0 := 'd')
      (rest := ['o']) (c := ' ') (post := (tyName t).toList ++ ' ' :: '{' :: '\n' ::
        (bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
          (bIndent n ++ '}' :: c :: post)))) (by decide) (by decide) (by rw [h'])
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s2 := seg_space (src := src) (pre := pre ++ ['d', 'o']) (d := 'i')
      (post := y ++ ' ' :: '{' :: '\n' :: (bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' ::
        '\n' :: (bIndent n ++ '}' :: c :: post)))) (by rw [h', hy]; simp) (by decide) (by decide)
    have s3 := Silmaril.Proofs.Wasm.Wax.Full.LexInt.NumModule.seg_tyName (src := src)
      (pre := pre ++ ['d', 'o', ' ']) (tyName t) (tyName_ok t) (c := ' ')
      (post := '{' :: '\n' :: (bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
        (bIndent n ++ '}' :: c :: post)))) (.inr rfl) (by rw [h']; simp)
    have s4 := seg_space (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList)
      (d := '{') (post := '\n' :: (bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
        (bIndent n ++ '}' :: c :: post)))) (by rw [h']; simp) (by decide) (by decide)
    have s5 := seg_fixed (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++ [' '])
      (s := "{") (t := .lbrace) (c0 := '{') (rest := []) (c := '\n')
      (post := bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
        (bIndent n ++ '}' :: c :: post))) (by decide) (by decide) (by rw [h']; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s6 := seg_nl (src := src)
      (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++ [' ', '{'])
      (post := bIndent (n + 1) ++ (e.stmtText t (n + 1) ++ ';' :: '\n' ::
        (bIndent n ++ '}' :: c :: post))) (by rw [h']; simp)
    have s7 := seg_ws (src := src)
      (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++ [' ', '{', '\n']) (d := d)
      (post := r ++ ';' :: '\n' :: (bIndent n ++ '}' :: c :: post)) (4 * (n + 1)) (by omega)
      (by rw [h', hS]; simp [hI]) (bhead_ne hd).1 (bhead_ne hd).2
    obtain ⟨n8, s8⟩ := hst (pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++ [' ', '{', '\n'] ++
      bIndent (n + 1)) ('\n' :: (bIndent n ++ '}' :: c :: post)) (by rw [h']; simp)
    have s9 := seg_fixed (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++
        [' ', '{', '\n'] ++ bIndent (n + 1) ++ e.stmtText t (n + 1))
      (s := ";") (t := .semi) (c0 := ';') (rest := []) (c := '\n')
      (post := bIndent n ++ '}' :: c :: post) (by decide) (by decide) (by rw [h']; simp)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have s10 := seg_nl (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++
        [' ', '{', '\n'] ++ bIndent (n + 1) ++ e.stmtText t (n + 1) ++ [';'])
      (post := bIndent n ++ '}' :: c :: post) (by rw [h']; simp)
    have s11 := seg_ws (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++
        [' ', '{', '\n'] ++ bIndent (n + 1) ++ e.stmtText t (n + 1) ++ [';', '\n']) (d := '}')
      (post := c :: post) (4 * n) (by omega) (by rw [h']; simp [hI]) (by decide) (by decide)
    have s12 := seg_rbrace (src := src) (pre := pre ++ ['d', 'o', ' '] ++ (tyName t).toList ++
        [' ', '{', '\n'] ++ bIndent (n + 1) ++ e.stmtText t (n + 1) ++ [';', '\n'] ++ bIndent n)
      (post := post) (c := c) (by rw [h']; simp) hc
    refine ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq
      (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp [String.length_toList])) s3 (by simp))
      s4 (by simp [String.length_toList]; omega)) s5 (by simp [String.length_toList]; omega)) s6 (by simp [String.length_toList]; omega)) s7 (by simp [String.length_toList]; omega)) s8 (by simp [hI, String.length_toList]; omega)) s9
      (by simp [String.length_toList]; omega)) s10 (by simp [String.length_toList]; omega)) s11 (by simp [hI, String.length_toList]; omega)) s12
      (by simp [hI, String.length_toList]; omega)).congr rfl ?_ rfl ?_⟩
    · simp [hI, String.length_toList]; omega
    · simp [BTree.kinds, BTree.stmtKinds]

/-- **A statement**: `e.stmtText t n` before its `;` lexes to `e.stmtKinds t`. -/
theorem seg_stmt (t : IntType) (e : BTree) (n : Nat) (hn : 1 ≤ n)
    {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ e.stmtText t n ++ ';' :: post) :
    ∃ m, RunSeg src pre.length (pre.length + (e.stmtText t n).length) m (e.stmtKinds t) := by
  unfold BTree.stmtText at h ⊢
  unfold BTree.stmtKinds
  split
  · rename_i hs
    simp only [hs, ↓reduceIte] at h
    obtain ⟨d, r, hBt, hd⟩ := text_head t n e 1
    have s1 := seg_lparen' (src := src) (pre := pre) (d := d)
      (post := r ++ ')' :: ';' :: post) (by rw [h, hBt]; simp) hd
    obtain ⟨n2, s2⟩ := seg_b t e n 1 hn (src := src) (pre := pre ++ ['('])
      (post := ';' :: post) (c := ')') (by rw [h]; simp) (.inr (.inl rfl))
    have s3 := seg_rparen (src := src) (pre := pre ++ ['('] ++ e.text t n 1)
      (post := post) (c := ';') (by rw [h]; simp) (.inr (.inr (.inr rfl)))
    refine ⟨_, (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3 (by simp; omega)).congr rfl
      (by simp; omega) rfl ?_⟩
    simp [kinds_low t e 1 (by omega)]
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨m, hm⟩ := seg_b t e n 1 hn h (.inr (.inr (.inr rfl)))
    exact ⟨m, hm.congr rfl rfl rfl (kinds_low t e 1 (by omega))⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.EBlockLex
