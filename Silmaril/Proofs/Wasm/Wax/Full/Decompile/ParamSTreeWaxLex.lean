module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree

@[expose] public section

/-! Production lexer segments for the rendered pieces of an `STree`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-! ## Segments and their boundaries -/

/-- A piece can be read at any offset before a scalar accepted by `follows`. -/
private structure Segment (cs : List Char) (ks : List Token) (follows : Char → Prop) : Prop where
  run : ∀ {src : LexSource} {pre post : List Char} {c : Char},
    src.chars.toList = pre ++ cs ++ c :: post → follows c →
    ∃ m, RunSeg src pre.length (pre.length + cs.length) m ks

private def Starts (cs : List Char) (accepted : Char → Prop) : Prop :=
  ∃ d r, cs = d :: r ∧ accepted d

private theorem Starts.append {cs : List Char} {accepted : Char → Prop}
    (h : Starts cs accepted) (rest : List Char) : Starts (cs ++ rest) accepted := by
  obtain ⟨d, r, rfl, hd⟩ := h
  exact ⟨d, r ++ rest, rfl, hd⟩

private theorem Starts.mono {cs : List Char} {p q : Char → Prop}
    (h : Starts cs p) (imp : ∀ c, p c → q c) : Starts cs q := by
  obtain ⟨d, r, h, hd⟩ := h
  exact ⟨d, r, h, imp d hd⟩

private theorem Segment.append {a b : List Char} {ka kb : List Token} {f g : Char → Prop}
    (ha : Segment a ka f) (hb : Segment b kb g) (hd : Starts b f) :
    Segment (a ++ b) (ka ++ kb) g := by
  constructor
  intro src pre post c h hc
  obtain ⟨d, r, rfl, hd⟩ := hd
  obtain ⟨_, sa⟩ := ha.run (src := src) (pre := pre) (post := r ++ c :: post)
    (by simpa only [List.append_assoc, List.cons_append] using h) hd
  obtain ⟨_, sb⟩ := hb.run (src := src) (pre := pre ++ a) (post := post)
    (by simpa only [List.append_assoc] using h) hc
  exact ⟨_, (sa.seq sb (by simp)).congr rfl (by simp [List.length_append]; omega) rfl rfl⟩

private def ExprHead (c : Char) : Prop := c = 'x' ∨ c = '(' ∨ c = 'd' ∨ c = 'i'

private def NotHorizontal (c : Char) : Prop := c ≠ ' ' ∧ c ≠ '\t'

private theorem head_not_horizontal {c : Char} (h : ExprHead c) : NotHorizontal c := by
  unfold NotHorizontal
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem starts_paren (p : Bool) (cs : List Char) (h : Starts cs ExprHead) :
    Starts (stParen p cs) ExprHead := by
  cases p
  · exact h
  · exact ⟨'(', cs ++ [')'], rfl, .inr (.inl rfl)⟩

private theorem text_head : ∀ (e : STree) (n p : Nat), Starts (e.text n p) ExprHead
  | .local k, _, _ => by
    obtain ⟨d, hd, _⟩ := localName_toList k
    exact ⟨'x', ['_', d], hd, .inl rfl⟩
  | .bin o a b, n, p => by
    unfold STree.text
    apply starts_paren
    split
    · simpa only [List.append_assoc, List.cons_append] using
        (text_head a n 13).append ('.' :: (rotName o).toList ++ '(' :: b.text n 2 ++ [')'])
    · simpa only [List.append_assoc, List.cons_append] using
        (text_head a n (binLvl o)).append (' ' :: (binSpell o).toList ++ ' ' :: b.text n (binLvl o + 1))
  | .blk _, _, _ => ⟨'d', _, rfl, .inr (.inr (.inl rfl))⟩
  | .ite .., _, _ => ⟨'i', _, rfl, .inr (.inr (.inr rfl))⟩

private theorem lex_lparen : Segment ['('] [.lparen] ExprHead := by
  constructor
  intro src pre post c h hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact ⟨1, seg_fixed (s := "(") (c0 := '(') (rest := []) (by decide) (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem lex_rparen : Segment [')'] [.rparen] ExprFollow := by
  constructor
  intro src pre post c h hc
  exact ⟨1, seg_rparen h hc⟩

private theorem lex_parens (wrap : Bool) {cs : List Char} {ks : List Token}
    (hh : Starts cs ExprHead) (h : Segment cs ks ExprFollow) :
    Segment (stParen wrap cs) (stParenKinds wrap ks) ExprFollow := by
  cases wrap
  · exact h
  · have hr := h.append lex_rparen ⟨')', [], rfl, .inr (.inl rfl)⟩
    exact lex_lparen.append hr (hh.append _)

private theorem lex_space : Segment [' '] [] NotHorizontal := by
  constructor
  intro src pre post c h hc
  exact ⟨1, seg_space h hc.1 hc.2⟩

private theorem lex_indent (n : Nat) : Segment (bIndent n) [] NotHorizontal := by
  constructor
  intro src pre post c h hc
  cases n with
  | zero => exact ⟨0, by simpa [bIndent] using RunSeg.refl (src := src) pre.length⟩
  | succ n =>
    have step := step_spaces (n := 4 * (n + 1)) (by omega) h hc.1 hc.2
    exact ⟨1, by simpa [bIndent] using RunSeg.skip step (by omega)⟩

private theorem lex_newline : Segment ['\n'] [] (fun _ => True) := by
  constructor
  intro src pre post c h _
  exact ⟨1, RunSeg.skip (step_newline (src := src) (pre := pre) h) (Nat.lt_succ_self _)⟩

private theorem lex_lbrace : Segment ['{'] [.lbrace] (· = '\n') := by
  constructor
  intro src pre post c h hc
  subst c
  exact ⟨1, seg_fixed (s := "{") (c0 := '{') (rest := []) (by decide) (by decide) h
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem lex_rbrace : Segment ['}'] [.rbrace] ExprFollow := by
  constructor
  intro src pre post c h hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    exact ⟨1, seg_fixed (s := "}") (c0 := '}') (rest := []) (by decide) (by decide) h
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem lex_semi : Segment [';'] [.semi] (· = '\n') := by
  constructor
  intro src pre post c h hc
  subst c
  exact ⟨1, seg_fixed (s := ";") (c0 := ';') (rest := []) (by decide) (by decide) h
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem lex_braced (n : Nat) {cs : List Char} {ks : List Token}
    (hh : Starts cs ExprHead) (h : Segment cs ks ExprFollow) :
    Segment (stBraced n cs) (stBracedKinds ks) ExprFollow := by
  have r := (lex_indent n).append lex_rbrace ⟨'}', [], rfl, by unfold NotHorizontal; decide⟩
  have endLine := lex_newline.append r (by
    cases n with
    | zero => exact ⟨'}', [], rfl, trivial⟩
    | succ n => exact ⟨' ', _, rfl, trivial⟩)
  have tail := lex_semi.append endLine ⟨'\n', _, rfl, rfl⟩
  have body := h.append tail ⟨';', _, rfl, .inr (.inr (.inr rfl))⟩
  have indented := (lex_indent (n + 1)).append body
    ((hh.mono (fun _ => head_not_horizontal)).append _)
  have line := lex_newline.append indented ⟨' ', _, rfl, trivial⟩
  simpa [stBraced, stBracedKinds, List.append_assoc] using
    lex_lbrace.append line ⟨'\n', _, rfl, rfl⟩

private theorem lex_fixed_space {s : String} {t : Token} {c0 : Char} {rest : List Char}
    (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ Lex.fixedTokens)
    (hp : PlainStart c0 = true) (hbs : (rest ++ [' ']).head?.getD ' ' ≠ '\\')
    (hl : NoLonger (c0 :: rest) ' ' = true) (hid : IdentShort (c0 :: rest) ' ' = true)
    (hne : t ≠ .eof) : Segment s.toList [t] (· = ' ') := by
  constructor
  intro src pre post c h hc
  subst c
  rw [hs] at h ⊢
  exact ⟨1, seg_fixed hs hmem h hp hbs hl hid hne⟩

private theorem lex_do : Segment "do".toList [.do_] (· = ' ') := by
  apply lex_fixed_space (c0 := 'd') (rest := ['o']) <;> decide

private theorem lex_if : Segment "if".toList [.if_] (· = ' ') := by
  apply lex_fixed_space (c0 := 'i') (rest := ['f']) <;> decide

private theorem lex_else : Segment "else".toList [.else_] (· = ' ') := by
  apply lex_fixed_space (c0 := 'e') (rest := ['l', 's', 'e']) <;> decide

private theorem lex_fatarrow : Segment "=>".toList [.fatarrow] (· = ' ') := by
  apply lex_fixed_space (c0 := '=') (rest := ['>']) <;> decide

private theorem lex_i32 : Segment "i32".toList [.ident "i32"] (· = ' ') := by
  constructor
  intro src pre post c h hc
  subst c
  have hs := step_ident' (c0 := 'i') (rest := ['3', '2']) h (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨1, RunSeg.tok hs (by simp) (by simp)⟩

/-! ## Composition over the rendered tree -/

private theorem lex_stmt_of_expr (e : STree) (n : Nat)
    (he : Segment (e.text n 1) (e.kinds 1) ExprFollow) :
    Segment (e.stmtText n) e.stmtKinds ExprFollow :=
  lex_parens e.startsWithBlock (text_head e n 1) he

private theorem lex_block_body (e : STree) (n : Nat)
    (he : Segment (e.text (n + 1) 1) (e.kinds 1) ExprFollow) :
    Segment (stBraced n (e.stmtText (n + 1))) (stBracedKinds e.stmtKinds) ExprFollow :=
  lex_braced n (starts_paren _ _ (text_head e (n + 1) 1)) (lex_stmt_of_expr e _ he)

private theorem lex_typed_body (n : Nat) {cs : List Char} {ks : List Token}
    (h : Segment (stBraced n cs) ks ExprFollow) :
    Segment ("i32 ".toList ++ stBraced n cs) (.ident "i32" :: ks) ExprFollow := by
  have hs := lex_space.append h ⟨'{', _, rfl, by unfold NotHorizontal; decide⟩
  exact lex_i32.append hs ⟨' ', _, rfl, rfl⟩

private theorem lex_bin_infix (o : IntBinOp) (ho : isRot o = false)
    {a b : List Char} {ak bk : List Token} (hb : Starts b ExprHead)
    (sa : Segment a ak ExprFollow) (sb : Segment b bk ExprFollow) :
    Segment (a ++ ' ' :: (binSpell o).toList ++ ' ' :: b) (ak ++ binTok o :: bk) ExprFollow := by
  have sop : Segment (binSpell o).toList [binTok o] (· = ' ') := by
    constructor
    intro src pre post c h hc
    subst c
    exact ⟨1, seg_op o ho h⟩
  obtain ⟨d, r, hr, hd1, hd2⟩ := binSpell_head ho
  have rhs := lex_space.append sb (hb.mono (fun _ => head_not_horizontal))
  have opRhs := sop.append rhs ⟨' ', _, rfl, rfl⟩
  have spaced := lex_space.append opRhs ⟨d, r ++ ' ' :: b, by rw [hr]; rfl, ⟨hd1, hd2⟩⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    sa.append spaced ⟨' ', _, rfl, .inl rfl⟩

private theorem lex_bin_rot (o : IntBinOp) {a b : List Char} {ak bk : List Token}
    (hb : Starts b ExprHead) (sa : Segment a ak ExprFollow) (sb : Segment b bk ExprFollow) :
    Segment (a ++ '.' :: (rotName o).toList ++ '(' :: b ++ [')'])
      (ak ++ [.dot, .ident (rotName o), .lparen] ++ bk ++ [.rparen]) ExprFollow := by
  have dot : Segment ['.'] [.dot] (· = 'r') := by
    constructor
    intro src pre post c h hc
    subst c
    exact ⟨1, seg_dot h⟩
  have name : Segment (rotName o).toList [.ident (rotName o)] (· = '(') := by
    constructor
    intro src pre post c h hc
    subst c
    exact ⟨1, seg_rotName o h⟩
  have arg := sb.append lex_rparen ⟨')', [], rfl, .inr (.inl rfl)⟩
  have args := lex_lparen.append arg (hb.append _)
  have call := name.append args ⟨'(', _, rfl, rfl⟩
  obtain ⟨d, hd, _⟩ := rotName_toList (o := o)
  have callHead : Starts ((rotName o).toList ++ (['('] ++ (b ++ [')']))) (· = 'r') := by
    rw [hd]
    exact ⟨'r', _, rfl, rfl⟩
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    sa.append (dot.append call callHead) ⟨'.', _, rfl, .inr (.inr (.inl rfl))⟩

private theorem lex_expr : ∀ (e : STree) (n p : Nat),
    Segment (e.text n p) (e.kinds p) ExprFollow
  | .local k, _, _ => ⟨fun h hc => ⟨1, seg_leaf k h hc⟩⟩
  | .bin o a b, n, p => by
    unfold STree.text STree.kinds
    apply lex_parens
    · cases hr : isRot o
      · simpa only [Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append] using
          (text_head a n (binLvl o)).append (' ' :: (binSpell o).toList ++ ' ' :: b.text n (binLvl o + 1))
      · simpa only [ite_true, List.append_assoc, List.cons_append] using
          (text_head a n 13).append ('.' :: (rotName o).toList ++ '(' :: b.text n 2 ++ [')'])
    · cases hr : isRot o
      · simp only [Bool.false_eq_true, ite_false]
        exact lex_bin_infix o hr (text_head b n _) (lex_expr a n _) (lex_expr b n _)
      · simp only [ite_true]
        exact lex_bin_rot o (text_head b n _) (lex_expr a n _) (lex_expr b n _)
  | .blk e, n, _ => by
    have braced := lex_typed_body n (lex_block_body e n (lex_expr e (n + 1) 1))
    have spaced := lex_space.append braced ⟨'i', _, rfl, by unfold NotHorizontal; decide⟩
    exact lex_do.append spaced ⟨' ', _, rfl, rfl⟩
  | .ite c a b, n, _ => by
    have yesBody := lex_typed_body n (lex_block_body a n (lex_expr a (n + 1) 1))
    have noBody := lex_block_body b n (lex_expr b (n + 1) 1)
    have elseSpace := lex_space.append noBody ⟨'{', _, rfl, by unfold NotHorizontal; decide⟩
    have elseBody := lex_else.append elseSpace ⟨' ', _, rfl, rfl⟩
    have elseClause := lex_space.append elseBody ⟨'e', _, rfl, by unfold NotHorizontal; decide⟩
    have branches := yesBody.append elseClause ⟨' ', _, rfl, .inl rfl⟩
    have branchesSpace := lex_space.append branches ⟨'i', _, rfl, by unfold NotHorizontal; decide⟩
    have arrow := lex_fatarrow.append branchesSpace ⟨' ', _, rfl, rfl⟩
    have arrowSpace := lex_space.append arrow ⟨'=', _, rfl, by unfold NotHorizontal; decide⟩
    have cond := (lex_expr c n 2).append arrowSpace ⟨' ', _, rfl, .inl rfl⟩
    have condSpace := lex_space.append cond
      (((text_head c n 2).mono (fun _ => head_not_horizontal)).append _)
    have hi : "if ".toList = "if".toList ++ [' '] := rfl
    have harr : " => i32 ".toList = [' '] ++ "=>".toList ++ [' '] ++ "i32 ".toList := rfl
    have hel : " else ".toList = [' '] ++ "else".toList ++ [' '] := rfl
    simpa only [STree.text, STree.kinds, STree.stmtText, STree.stmtKinds, hi, harr, hel,
      List.append_assoc, List.cons_append, List.nil_append] using
        lex_if.append condSpace ⟨' ', _, rfl, rfl⟩

theorem seg_stExpr (e : STree) (n p : Nat) {src : LexSource}
    {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ e.text n p ++ c :: post) (hc : ExprFollow c) :
    ∃ m, RunSeg src pre.length (pre.length + (e.text n p).length) m (e.kinds p) :=
  (lex_expr e n p).run h hc

theorem seg_stStmt (e : STree) (n : Nat) {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ e.stmtText n ++ ';' :: post) :
    ∃ m, RunSeg src pre.length (pre.length + (e.stmtText n).length) m e.stmtKinds :=
  (lex_stmt_of_expr e n (lex_expr e n 1)).run h (.inr (.inr (.inr rfl)))

/-! ## The shared statement and module lexer contracts -/

private theorem paren_ascii (wrap : Bool) {cs : List Char}
    (h : cs.all (fun c => decide (c.toNat < 128)) = true) :
    (stParen wrap cs).all (fun c => decide (c.toNat < 128)) = true := by
  cases wrap <;> simp [stParen, List.all_append, h]

private theorem braced_ascii (n : Nat) {cs : List Char}
    (h : cs.all (fun c => decide (c.toNat < 128)) = true) :
    (stBraced n cs).all (fun c => decide (c.toNat < 128)) = true := by
  simp [stBraced, bIndent, List.all_append, List.all_replicate, h]

private theorem text_ascii : ∀ (e : STree) (n p : Nat),
    (e.text n p).all (fun c => decide (c.toNat < 128)) = true
  | .local k, _, _ => by
    obtain ⟨d, hd, h⟩ := localName_toList k
    rw [STree.text, hd]
    rcases h with rfl | rfl <;> decide
  | .bin o a b, n, _ => by
    unfold STree.text
    apply paren_ascii
    split
    · obtain ⟨d, hd, h⟩ := rotName_toList (o := o)
      rw [hd]
      rcases h with rfl | rfl <;> simp [List.all_append, text_ascii a n 13, text_ascii b n 2]
    · have hs : (binSpell o).toList.all (fun c => decide (c.toNat < 128)) = true := by
        cases o with
        | div s | rem s | shr s => cases s <;> decide
        | _ => decide
      simp [List.all_append, text_ascii a n (binLvl o), text_ascii b n (binLvl o + 1), hs]
  | .blk e, n, _ => by
    simp [STree.text, braced_ascii n (paren_ascii _ (text_ascii e (n + 1) 1))]
  | .ite c a b, n, _ => by
    simp [STree.text, List.all_append, text_ascii c n 2,
      braced_ascii n (paren_ascii _ (text_ascii a (n + 1) 1)),
      braced_ascii n (paren_ascii _ (text_ascii b (n + 1) 1))]

theorem stmtLex_st (e : STree) (n : Nat) : StmtLex ⟨e.stmtText n, e.stmtKinds⟩ := by
  obtain ⟨d, r, hd, hh⟩ := starts_paren e.startsWithBlock _ (text_head e n 1)
  exact ⟨⟨d, r, hd, head_not_horizontal hh⟩,
    fun c hc => of_decide_eq_true (List.all_eq_true.mp (paren_ascii _ (text_ascii e n 1)) c hc),
    fun _ _ _ h => seg_stStmt e n h⟩

theorem lex_stModule (e : STree) :
    ∃ ts, lex (stModuleText e).toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = boundModKinds .i32 (e.stmtKinds ++ [.semi]) := by
  simpa [stModuleText, stmtsLit, stmtsKinds] using
    lex_boundStmtModule .i32 ⟨e.stmtText 1, e.stmtKinds⟩ [] (stmtLex_st e 1) (by simp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.STreeWaxLex
