module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.RunSeg
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs

@[expose] public section

/-! # Proofs: render and lex an operator tree

* `render_opTree`: the production renderer prints `opText p e`, by induction over the tree.
* `seg_opTree`: production `Lex.run` reads `opText p e` as `OpTree.kinds p e`, at any position,
  before any `ExprFollow` scalar. By induction over the tree, each node is a chain of
  run segments (`RunSeg.seq`). Every token's longest-match competitors are bounded by the
  follower lemmas of `LexInt.Steps`, against the scalar that follows the token: a subtree
  starts with `x` or `(` (`opText_head`), an operator spelling is followed by a space, and a
  subtree is followed by a space, `.`, `)` or the scalar after the whole expression. The
  operators `/s` and `/u` start with `/`, so their step is proved through `Start` directly:
  the comment rules need a second `/` or `*` (`best_fixed_start`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open PF PF2 PF3 PF4 PF5 PF8 PR

/-! ## Rendering -/

set_option linter.unusedSimpArgs false in
theorem render_opTree (n : Nat) : ∀ (e : OpTree) (p : Nat),
    Render.expr n p e.wax = .ok (String.ofList (opText p e))
  | .param k, p => by
    simp [OpTree.wax, Decompile.Convert.mk, Instr.noLoc, Instr.ofDesc, Decompile.Convert.ident,
      Located.noLoc, Decompile.Convert.L, Render.expr, Render.desc, opText]
    rfl
  | .bin o a b, p => by
    have ha := render_opTree n a
    have hb := render_opTree n b
    have hia : Render.isIntLit a.wax = false := by
      cases a <;> (try rename_i o' _ _; cases o') <;> rfl
    cases o <;> (try (rename_i s; cases s)) <;>
    simp [OpTree.wax, binBody, Decompile.Convert.intBinOp, Decompile.Convert.mk, Instr.noLoc,
      Instr.ofDesc, Decompile.Convert.ident, Located.noLoc, Decompile.Convert.L,
      Decompile.Convert.method, Render.expr, Render.desc, ha, hb, Render.binOp, Render.exprs, bind,
      Except.bind, pure, Except.pure, Decompile.Convert.signage, Render.signage, Render.pAdd,
      Render.pMul, Render.pCmp, Render.pShift, Render.pAnd, Render.pOr, Render.pXor,
      Render.pPostfix, Render.pAssign, opText, binLvl, isRot, binSpell, rotName, Render.paren,
      toString, hia] <;>
    (rw [← String.toList_inj]; split <;> simp)

/-! ## Shape of the text -/

theorem localName_toList (k : Fin 2) :
    ∃ d, (Decompile.Convert.localName k.val).toList = ['x', '_', d] ∧
      (d = '0' ∨ d = '1') := by
  match k with
  | ⟨0, _⟩ => exact ⟨'0', (by simp [Decompile.Convert.localName, String.toList_append]; rfl :
      (Decompile.Convert.localName 0).toList = ['x', '_', '0']), .inl rfl⟩
  | ⟨1, _⟩ => exact ⟨'1', (by
      simp [Decompile.Convert.localName, String.toList_append, Nat.toDigits_of_lt_base,
        (Nat.digitChar_eq_one.2 rfl : Nat.digitChar 1 = '1')]; rfl :
      (Decompile.Convert.localName 1).toList = ['x', '_', '1']), .inr rfl⟩

theorem opText_head : ∀ (e : OpTree) (p : Nat),
    ∃ d r, opText p e = d :: r ∧ (d = 'x' ∨ d = '(')
  | .param k, _ => by
    obtain ⟨d, hd, -⟩ := localName_toList k
    exact ⟨'x', ['_', d], by simp only [opText, hd], .inl rfl⟩
  | .bin o a b, p => by
    simp only [opText]
    split
    · exact ⟨'(', _, rfl, .inr rfl⟩
    · split
      · obtain ⟨d, r, h, hd⟩ := opText_head a 13
        exact ⟨d, _, by rw [h]; rfl, hd⟩
      · obtain ⟨d, r, h, hd⟩ := opText_head a (binLvl o)
        exact ⟨d, _, by rw [h]; rfl, hd⟩

/-! ## One-token segments -/

section Tokens

variable {src : LexSource} {pre post : List Char}

theorem seg_fixed {s : String} {t : Token} {c0 c : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (h : src.chars.toList = pre ++ (c0 :: rest) ++ c :: post) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) (hne : t ≠ .eof) :
    RunSeg src pre.length (pre.length + (c0 :: rest).length) 1 [t] :=
  RunSeg.tok (step_fixed hs hmem h hp hbs hl hid) (by simp) hne

theorem best_fixed_start {cs : Array Char} {rest : List Char} {c c0 : Char}
    {s : String} {t : Token} (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) (hst : Start cs pre.length c0)
    (hc0n : c0 ≠ 'n') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) :
    best cs pre.length = some (.fixed s t, (c0 :: rest).length) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  have hlen : 1 ≤ (c0 :: rest).length := by simp
  apply best_of_split (rules_split hAB) (fixed_some' h hs)
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmA, rfl⟩
    · rw [white_none hst] at hm; cases hm
    · rw [newline_none hst] at hm; cases hm
    · rw [lineComment_none hst] at hm; cases hm
    · rw [blockComment_none hst] at hm; cases hm
    · have hmem' : (s', t') ∈ fixedTokens := by rw [hAB]; simp [hmA]
      obtain ⟨hle, heq⟩ := fixed_bound h hl hmem' hm
      refine Nat.lt_of_le_of_ne hle fun e => ?_
      exact not_mem_spellings_before hAB hmA (String.toList_inj.mp ((heq e).trans hs.symm))
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨⟨s', t'⟩, hmB, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · have hmem' : (s', t') ∈ fixedTokens := by rw [hAB]; simp [hmB]
      exact (fixed_bound h hl hmem' hm).1
    · rw [int_none hst] at hm; cases hm
    · rw [PF3.float_none hst (nan_nil_of (at_first h) hc0n)] at hm; cases hm
    · exact ident_le_of_short h hid hm
    · rw [string_none hst] at hm; cases hm
    · rw [charPlain_none hst] at hm; cases hm
    · rw [charEscape_none hst] at hm; cases hm
    · rw [charUnicode_none hst] at hm; cases hm
    · rw [charHex_none hst] at hm; cases hm
    · rw [eof_none hst] at hm; cases hm
    · exact Nat.le_trans (complX_le hm) hlen
    · exact Nat.le_trans (any_le hm) hlen

/-- `/s` or `/u` followed by `c`: the comment rules do not fire on `/` then `s` or `u`. -/
theorem seg_slash {s : String} {t : Token} {d c : Char} (hs : s.toList = ['/', d])
    (hmem : (s, t) ∈ fixedTokens) (h : src.chars.toList = pre ++ ['/', d] ++ c :: post)
    (hd : d = 's' ∨ d = 'u') (hl : NoLonger ['/', d] c = true) (hne : t ≠ .eof) :
    RunSeg src pre.length (pre.length + 2) 1 [t] := by
  have h2 : src.chars[pre.length + 1]? = some d := by
    simpa using at_second (rest := [d]) h
  have hst : Start src.chars pre.length '/' :=
    ⟨at_first h, by decide, by decide, by decide,
      fun _ => by rw [h2]; rcases hd with rfl | rfl <;> decide,
      by rw [h2]; rcases hd with rfl | rfl <;> decide, fun e => absurd e (by decide)⟩
  have hb := best_fixed_start hs hmem h hst (by decide) hl
    (by simp [IdentShort, idStart, Identifier.asciiStart])
  have hstep : Lex.step src pre.length =
      .ok (some ⟨t, src.loc pre.length (pre.length + 2)⟩, pre.length + 2) := by
    simp only [Lex.step, hb]; rfl
  exact RunSeg.tok hstep (by simp) hne

theorem seg_space {d : Char} (h : src.chars.toList = pre ++ [' '] ++ d :: post) (h1 : d ≠ ' ')
    (h2 : d ≠ '\t') : RunSeg src pre.length (pre.length + 1) 1 [] :=
  RunSeg.skip (step_spaces (n := 1) (by decide) (by simpa using h) h1 h2) (by omega)

theorem seg_lparen {d : Char} (h : src.chars.toList = pre ++ ['('] ++ d :: post)
    (hd : d = 'x' ∨ d = '(') : RunSeg src pre.length (pre.length + 1) 1 [.lparen] := by
  rcases hd with rfl | rfl <;>
  exact seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_rparen {c : Char} (h : src.chars.toList = pre ++ [')'] ++ c :: post)
    (hc : ExprFollow c) : RunSeg src pre.length (pre.length + 1) 1 [.rparen] := by
  rcases hc with rfl | rfl | rfl | rfl <;>
  exact seg_fixed (s := ")") (c0 := ')') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem seg_leaf (k : Fin 2) {c : Char}
    (h : src.chars.toList = pre ++ (Decompile.Convert.localName k.val).toList ++ c :: post)
    (hc : ExprFollow c) :
    RunSeg src pre.length (pre.length + (Decompile.Convert.localName k.val).toList.length) 1
      [.ident (Decompile.Convert.localName k.val)] := by
  obtain ⟨d, hx, hd⟩ := localName_toList k
  rw [hx] at h ⊢
  have hxs : String.ofList ['x', '_', d] = Decompile.Convert.localName k.val := by
    rw [← hx, String.ofList_toList]
  rw [← hxs]
  rcases hd with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
  exact RunSeg.tok (step_ident' h (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp) (by simp)

/-- **An infix operator** followed by its space. -/
theorem seg_op (o : Silmaril.Wasm.IntBinOp) (hr : isRot o = false)
    (h : src.chars.toList = pre ++ (binSpell o).toList ++ ' ' :: post) :
    RunSeg src pre.length (pre.length + (binSpell o).toList.length) 1 [binTok o] := by
  match o with
  | .add => exact ((seg_fixed (s := "+") (t := .plus) (c0 := '+') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .sub => exact ((seg_fixed (s := "-") (t := .minus) (c0 := '-') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .mul => exact ((seg_fixed (s := "*") (t := .star) (c0 := '*') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .and => exact ((seg_fixed (s := "&") (t := .ampersand) (c0 := '&') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .or => exact ((seg_fixed (s := "|") (t := .pipe) (c0 := '|') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .xor => exact ((seg_fixed (s := "^") (t := .caret) (c0 := '^') (rest := []) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .shl => exact ((seg_fixed (s := "<<") (t := .shl) (c0 := '<') (rest := ['<']) (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .div .signed => exact ((seg_slash (s := "/s") (t := .slashs) (d := 's') (c := ' ') (by decide)
      (by decide)
      (by simpa [binSpell] using h) (by decide) (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .div .unsigned => exact ((seg_slash (s := "/u") (t := .slashu) (d := 'u') (c := ' ')
      (by decide) (by decide)
      (by simpa [binSpell] using h) (by decide) (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .rem .signed => exact ((seg_fixed (s := "%s") (t := .percents) (c0 := '%') (rest := ['s'])
      (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .rem .unsigned => exact ((seg_fixed (s := "%u") (t := .percentu) (c0 := '%') (rest := ['u'])
      (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .shr .signed => exact ((seg_fixed (s := ">>s") (t := .shrs) (c0 := '>') (rest := ['>', 's'])
      (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .shr .unsigned => exact ((seg_fixed (s := ">>u") (t := .shru) (c0 := '>') (rest := ['>', 'u'])
      (c := ' ')
      (by decide) (by decide) (by simpa [binSpell] using h) (by decide) (by decide) (by decide)
      (by decide) (by decide)).congr rfl
      (congrArg _ (by decide)) rfl (by decide))
  | .rotl | .rotr => simp [isRot] at hr

theorem seg_dot (h : src.chars.toList = pre ++ ['.'] ++ 'r' :: post) :
    RunSeg src pre.length (pre.length + 1) 1 [.dot] :=
  seg_fixed (s := ".") (c0 := '.') (rest := []) (by decide) (by decide) h (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem rotName_toList {o : Silmaril.Wasm.IntBinOp} :
    ∃ x, (rotName o).toList = ['r', 'o', 't', x] ∧ (x = 'l' ∨ x = 'r') := by
  unfold rotName
  split
  · exact ⟨'l', by decide, .inl rfl⟩
  · exact ⟨'r', by decide, .inr rfl⟩

theorem seg_rotName (o : Silmaril.Wasm.IntBinOp)
    (h : src.chars.toList = pre ++ (rotName o).toList ++ '(' :: post) :
    RunSeg src pre.length (pre.length + (rotName o).toList.length) 1 [.ident (rotName o)] := by
  obtain ⟨x, hx, hxv⟩ := rotName_toList (o := o)
  rw [hx] at h ⊢
  have hxs : String.ofList ['r', 'o', 't', x] = rotName o := by rw [← hx, String.ofList_toList]
  rw [← hxs]
  rcases hxv with rfl | rfl <;>
  exact RunSeg.tok (step_ident' h (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)) (by simp) (by simp)

theorem binSpell_head {o : Silmaril.Wasm.IntBinOp} (hr : isRot o = false) :
    ∃ d r, (binSpell o).toList = d :: r ∧ d ≠ ' ' ∧ d ≠ '\t' := by
  match o with
  | .add | .sub | .mul | .and | .or | .xor | .shl | .div .signed | .div .unsigned
  | .rem .signed | .rem .unsigned | .shr .signed | .shr .unsigned =>
    exact ⟨_, _, rfl, by decide, by decide⟩
  | .rotl | .rotr => simp [isRot] at hr

end Tokens

/-! ## The tree -/

/-- The text of a node without its parentheses. -/
def bodyText (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) : List Char :=
  if isRot o then opText 13 a ++ '.' :: (rotName o).toList ++ '(' :: opText 2 b ++ [')']
  else opText (binLvl o) a ++ ' ' :: (binSpell o).toList ++ ' ' :: opText (binLvl o + 1) b

/-- The kinds of a node without its parentheses. -/
def bodyKinds (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) : List Token :=
  if isRot o then a.kinds 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
  else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)

theorem opText_bin (p : Nat) (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) :
    opText p (.bin o a b) =
      if binLvl o < p then '(' :: (bodyText o a b ++ [')']) else bodyText o a b := rfl

theorem kinds_bin (p : Nat) (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) :
    (OpTree.bin o a b).kinds p =
      if binLvl o < p then .lparen :: (bodyKinds o a b ++ [.rparen]) else bodyKinds o a b := rfl

theorem bodyText_head (o : Silmaril.Wasm.IntBinOp) (a b : OpTree) :
    ∃ d r, bodyText o a b = d :: r ∧ (d = 'x' ∨ d = '(') := by
  unfold bodyText
  split
  · obtain ⟨d, r, h, hd⟩ := opText_head a 13
    exact ⟨d, _, by rw [h]; rfl, hd⟩
  · obtain ⟨d, r, h, hd⟩ := opText_head a (binLvl o)
    exact ⟨d, _, by rw [h]; rfl, hd⟩

theorem head_ne {d : Char} (hd : d = 'x' ∨ d = '(') : d ≠ ' ' ∧ d ≠ '\t' := by
  rcases hd with rfl | rfl <;> decide

/-- **The operator tree:** production `Lex.run` reads `opText p e` as `OpTree.kinds p e`, at any
scalar index, when it is followed by one of the four `ExprFollow` scalars. -/
theorem seg_opTree : ∀ (e : OpTree) (p : Nat) {src : LexSource} {pre post : List Char}
    {c : Char}, src.chars.toList = pre ++ opText p e ++ c :: post → ExprFollow c →
    ∃ n, RunSeg src pre.length (pre.length + (opText p e).length) n (e.kinds p)
  | .param k, _, _, _, _, _, h, hc => ⟨1, seg_leaf k h hc⟩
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
        obtain ⟨e0, r0, hB, he⟩ := opText_head b (binLvl o + 1)
        obtain ⟨n1, s1⟩ := seg_opTree a (binLvl o) (src := src) (pre := pre')
          (post := (binSpell o).toList ++ ' ' :: opText (binLvl o + 1) b ++ c' :: post')
          (c := ' ') (by rw [h']; simp) (.inl rfl)
        have s2 := seg_space (src := src) (pre := pre' ++ opText (binLvl o) a)
          (post := r ++ ' ' :: opText (binLvl o + 1) b ++ c' :: post') (d := d)
          (by rw [h', hS]; simp) hd1 hd2
        have s3 := seg_op (src := src) (pre := pre' ++ opText (binLvl o) a ++ [' '])
          (post := opText (binLvl o + 1) b ++ c' :: post') o hr (by rw [h']; simp)
        have s4 := seg_space (src := src)
          (pre := pre' ++ opText (binLvl o) a ++ [' '] ++ (binSpell o).toList)
          (post := r0 ++ c' :: post') (d := e0) (by rw [h', hB]; simp) (head_ne he).1
          (head_ne he).2
        obtain ⟨n5, s5⟩ := seg_opTree b (binLvl o + 1) (src := src)
          (pre := pre' ++ opText (binLvl o) a ++ [' '] ++ (binSpell o).toList ++ [' '])
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp)) s3
          (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)).congr rfl
          (by simp; omega) rfl (by simp)⟩
      · simp only [hr, ↓reduceIte] at h' ⊢
        obtain ⟨e0, r0, hB, he⟩ := opText_head b 2
        obtain ⟨x, hx, -⟩ := rotName_toList (o := o)
        obtain ⟨n1, s1⟩ := seg_opTree a 13 (src := src) (pre := pre')
          (post := (rotName o).toList ++ '(' :: opText 2 b ++ ')' :: c' :: post')
          (c := '.') (by rw [h']; simp) (.inr (.inr (.inl rfl)))
        have s2 := seg_dot (src := src) (pre := pre' ++ opText 13 a)
          (post := ['o', 't', x] ++ '(' :: opText 2 b ++ ')' :: c' :: post')
          (by rw [h', hx]; simp)
        have s3 := seg_rotName (src := src) (pre := pre' ++ opText 13 a ++ ['.'])
          (post := opText 2 b ++ ')' :: c' :: post') o (by rw [h']; simp)
        have s4 := seg_lparen (src := src)
          (pre := pre' ++ opText 13 a ++ ['.'] ++ (rotName o).toList)
          (post := r0 ++ ')' :: c' :: post') (d := e0) (by rw [h', hB]; simp) he
        obtain ⟨n5, s5⟩ := seg_opTree b 2 (src := src)
          (pre := pre' ++ opText 13 a ++ ['.'] ++ (rotName o).toList ++ ['('])
          (post := c' :: post') (c := ')') (by rw [h']; simp) (.inr (.inl rfl))
        have s6 := seg_rparen (src := src)
          (pre := pre' ++ opText 13 a ++ ['.'] ++ (rotName o).toList ++ ['('] ++ opText 2 b)
          (post := post') (c := c') (by rw [h']; simp) hc'
        exact ⟨_, (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq (RunSeg.seq s1 s2 (by simp))
          s3 (by simp; omega)) s4 (by simp; omega)) s5 (by simp; omega)) s6
          (by simp; omega)).congr rfl (by simp; omega) rfl (by simp)⟩
    rw [opText_bin] at h ⊢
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

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
