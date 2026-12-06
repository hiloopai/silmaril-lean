module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Thms
public import Silmaril.Formats.SExp.WatRender.Thms
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the production lexer reads Wax's rendering of a lowered operator tree

A text made of *pieces* (a space, a newline, `(`, `)`, a `Tidchar` word or a plain string) is
read by `lexGo .core3` as the pieces' tokens, provided the pieces are well formed: each word or
string is followed by a space, a newline or `)`; `(` is not followed by `;` or `@`; and the list
ends in whitespace (`lex_pieces`). Each piece costs one unit of fuel.

`waxText t e` is such a piece list: the header lines (fixed per type), one line per body
instruction, then `)`. Its tokens bracket to `waxTree t e`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

inductive Piece where
  | sp | nl | lp | rp
  | word (w : String)
  | str (s : String)

def Piece.chars : Piece → Chars
  | .sp => [' ']
  | .nl => ['\n']
  | .lp => ['(']
  | .rp => [')']
  | .word w => w.toList
  | .str s => '"' :: (s.toList ++ ['"'])

def Piece.toks : Piece → List Tok
  | .sp | .nl => []
  | .lp => [.lp]
  | .rp => [.rp]
  | .word w => [.atom (classify w.toList)]
  | .str s => [.atom (.str (s.toList.flatMap String.utf8EncodeChar))]

def charsOf (ps : List Piece) : Chars := ps.flatMap Piece.chars

def toksOf (ps : List Piece) : List Tok := ps.flatMap Piece.toks

/-- A piece that may follow a word or a string. -/
def Piece.follows : Piece → Bool
  | .sp | .nl | .rp => true
  | _ => false

/-- A piece that may follow `(`. -/
def Piece.afterLp : Piece → Bool
  | .word w => decide (w.toList ≠ [] ∧ w.toList.head? ≠ some ';' ∧ w.toList.head? ≠ some '@')
  | _ => true

def wordOK (w : String) : Bool := decide (w.toList ≠ [] ∧ ∀ c ∈ w.toList, IsIdChar c)

def strOK (s : String) : Bool :=
  decide ((∀ c ∈ s.toList, PlainStrChar c) ∧
    (s.toList.flatMap String.utf8EncodeChar).length < 2 ^ 32)

def pairOK : Piece → Piece → Bool
  | .word w, q => wordOK w && q.follows
  | .str s, q => strOK s && q.follows
  | .lp, q => q.afterLp
  | _, _ => true

def isWs : Piece → Bool
  | .sp | .nl => true
  | _ => false

def WF : List Piece → Bool
  | [] => true
  | [p] => isWs p
  | p :: q :: ps => pairOK p q && WF (q :: ps)

theorem lexGo_space (n : Nat) (rest : Chars) :
    lexGo .core3 (n + 1) (' ' :: rest) = lexGo .core3 n rest := by
  simp [lexGo, IsSpaceChar]

theorem lexGo_newline (n : Nat) (rest : Chars) :
    lexGo .core3 (n + 1) ('\n' :: rest) = lexGo .core3 n rest := by
  simp [lexGo, IsSpaceChar]

theorem lexGo_rp (n : Nat) (rest : Chars) :
    lexGo .core3 (n + 1) (')' :: rest) = (Tok.rp :: ·) <$> lexGo .core3 n rest := by
  simp [lexGo, IsSpaceChar]

theorem lexGo_lp (n : Nat) (rest : Chars) (h1 : rest.head? ≠ some ';')
    (h2 : rest.head? ≠ some '@') :
    lexGo .core3 (n + 1) ('(' :: rest) = (Tok.lp :: ·) <$> lexGo .core3 n rest := by
  simp [lexGo, IsSpaceChar, h1, h2]

theorem safe_of_follows {q : Piece} {qs : List Piece} {R : Chars} (h : q.follows = true) :
    SafeNext (charsOf (q :: qs) ++ R) := by
  intro c hc
  cases q <;> simp [Piece.follows, charsOf, Piece.chars] at h hc ⊢ <;> subst hc <;> simp

theorem head_of_afterLp {q : Piece} {qs : List Piece} {R : Chars} (h : q.afterLp = true) :
    (charsOf (q :: qs) ++ R).head? ≠ some ';' ∧ (charsOf (q :: qs) ++ R).head? ≠ some '@' := by
  cases q with
  | word w =>
    simp only [Piece.afterLp, decide_eq_true_eq] at h
    obtain ⟨hne, h1, h2⟩ := h
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
    rw [hc] at h1 h2
    simp_all [charsOf, Piece.chars]
  | _ => simp [charsOf, Piece.chars]

theorem chars_length_pos {p : Piece} {q : Piece} (h : pairOK p q = true) :
    1 ≤ p.chars.length := by
  cases p with
  | word w =>
    simp only [pairOK, wordOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Piece.chars]
    exact List.length_pos_of_ne_nil h.1.1
  | _ => simp [Piece.chars]

/-- **Lexing well-formed pieces.** -/
theorem lex_pieces : ∀ (ps : List Piece), WF ps = true → ∀ (R : Chars) (ts : List Tok) (M : Nat),
    (∀ m ≥ M, lexGo .core3 m R = some ts) →
    ∀ m ≥ M + (charsOf ps).length, lexGo .core3 m (charsOf ps ++ R) = some (toksOf ps ++ ts)
  | [], _, R, ts, M, hR, m, hm => by
    simpa [charsOf, toksOf] using hR m (by simpa [charsOf] using hm)
  | [p], hw, R, ts, M, hR, m, hm => by
    cases p <;> simp only [WF, isWs] at hw <;> cases hw
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [charsOf, Piece.chars] at hm; omega⟩
      simp only [charsOf, Piece.chars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, lexGo_space]
      simpa [toksOf, Piece.toks] using hR m' (by simp [charsOf, Piece.chars] at hm; omega)
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [charsOf, Piece.chars] at hm; omega⟩
      simp only [charsOf, Piece.chars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, lexGo_newline]
      simpa [toksOf, Piece.toks] using hR m' (by simp [charsOf, Piece.chars] at hm; omega)
  | p :: q :: ps, hw, R, ts, M, hR, m, hm => by
    simp only [WF, Bool.and_eq_true] at hw
    obtain ⟨hpq, hrest⟩ := hw
    have ih := lex_pieces (q :: ps) hrest R ts M hR
    have hpos := chars_length_pos hpq
    have hlen : (charsOf (p :: q :: ps)).length = p.chars.length + (charsOf (q :: ps)).length := by
      simp [charsOf]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : m' ≥ M + (charsOf (q :: ps)).length := by omega
    have hsplit : charsOf (p :: q :: ps) ++ R = p.chars ++ (charsOf (q :: ps) ++ R) := by
      simp [charsOf]
    have htoks : toksOf (p :: q :: ps) ++ ts = p.toks ++ (toksOf (q :: ps) ++ ts) := by
      simp [toksOf]
    rw [hsplit, htoks]
    cases p with
    | sp =>
      simp only [Piece.chars, List.cons_append, List.nil_append, lexGo_space, Piece.toks]
      simpa using ih m' hm'
    | nl =>
      simp only [Piece.chars, List.cons_append, List.nil_append, lexGo_newline, Piece.toks]
      simpa using ih m' hm'
    | lp =>
      obtain ⟨h1, h2⟩ := head_of_afterLp (qs := ps) (R := R) (by simpa [pairOK] using hpq)
      simp only [Piece.chars, List.cons_append, List.nil_append, lexGo_lp _ _ h1 h2, Piece.toks,
        ih m' hm']
      rfl
    | rp =>
      simp only [Piece.chars, List.cons_append, List.nil_append, lexGo_rp, Piece.toks, ih m' hm']
      rfl
    | word w =>
      simp only [pairOK, wordOK, Bool.and_eq_true, decide_eq_true_eq] at hpq
      obtain ⟨⟨hne, hid⟩, hf⟩ := hpq
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
      simp only [Piece.chars, Piece.toks, hc]
      have hrun := lexGo_run (cs := cs) (rest := charsOf (q :: ps) ++ R) m' (hid c (by simp [hc]))
        (fun d hd => hid d (by simp [hc, hd])) (safe_of_follows hf)
      rw [List.cons_append] at hrun
      rw [List.cons_append, hrun, ih m' hm']
      rfl
    | str s =>
      simp only [pairOK, strOK, Bool.and_eq_true, decide_eq_true_eq] at hpq
      obtain ⟨⟨hpl, hl⟩, hf⟩ := hpq
      have hs := lexGo_str (rest := charsOf (q :: ps) ++ R) m' hpl hl (safe_of_follows hf)
      rw [List.cons_append] at hs
      simp only [Piece.chars, Piece.toks, List.cons_append, List.append_assoc, List.nil_append]
      rw [hs, ih m' hm']
      rfl

/-! ## The pieces of Wax's rendering -/

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target

def headerPieces (t : Silmaril.Wasm.IntType) : List Piece :=
  let T := Piece.word (typeWord t)
  [.lp, .word "type", .sp, .word "$t_0", .sp, .lp, .word "func", .sp, .lp, .word "param", .sp, T,
    .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .rp, .rp, .nl,
   .lp, .word "func", .sp, .word "$f_0", .sp, .lp, .word "export", .sp, .str "run", .rp, .sp, .lp,
    .word "type", .sp, .word "$t_0", .rp, .nl,
   .sp, .sp, .lp, .word "param", .sp, .word "$x_0", .sp, T, .rp, .sp, .lp, .word "param", .sp,
    .word "$x_1", .sp, T, .rp, .sp, .lp, .word "result", .sp, T, .rp, .nl]

def instrPieces : TInstr → List Piece
  | .localGet (.id n) => [.sp, .sp, .word "local.get", .sp, .word ("$" ++ n), .nl]
  | .binOp op => [.sp, .sp, .word (Wat.binOp op), .nl]
  | _ => []

def allPieces (t : Silmaril.Wasm.IntType) (e : OpTree) : List Piece :=
  headerPieces t ++ (e.tcode t).flatMap instrPieces ++ [.rp, .nl]

theorem toList_join_map {α : Type} (g : α → String) :
    ∀ xs : List α, (String.join (xs.map g)).toList = xs.flatMap fun x => (g x).toList
  | [] => by simp
  | x :: xs => by simp [String.join_cons, toList_join_map g xs]

theorem localName_zero : Decompile.Convert.localName 0 = "x_0" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_zero]
  rfl

theorem localName_one : Decompile.Convert.localName 1 = "x_1" := by
  simp only [Decompile.Convert.localName, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits,
    Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem header_eq_i32 : waxHeader .i32 =
    [⟨0, "(type $t_0 (func (param i32 i32) (result i32)))"⟩,
     ⟨0, "(func $f_0 (export \"run\") (type $t_0)"⟩,
     ⟨1, "(param $x_0 i32) (param $x_1 i32) (result i32)"⟩] := by decide

theorem header_eq_i64 : waxHeader .i64 =
    [⟨0, "(type $t_0 (func (param i64 i64) (result i64)))"⟩,
     ⟨0, "(func $f_0 (export \"run\") (type $t_0)"⟩,
     ⟨1, "(param $x_0 i64) (param $x_1 i64) (result i64)"⟩] := by decide

theorem header_chars (t : Silmaril.Wasm.IntType) :
    ((waxHeader t).flatMap fun l => (l.render ++ "\n").toList) = charsOf (headerPieces t) := by
  cases t
  · rw [header_eq_i32]; rfl
  · rw [header_eq_i64]; rfl

theorem leaf_chars (k : Fin 2) :
    ((bodyLine (.localGet (.id (Decompile.Convert.localName k.val)))).render ++ "\n").toList =
      charsOf (instrPieces (.localGet (.id (Decompile.Convert.localName k.val)))) := by
  obtain ⟨n, hn⟩ := k
  match n, hn with
  | 0, _ =>
    change ((bodyLine (.localGet (.id (Decompile.Convert.localName 0)))).render ++ "\n").toList =
      charsOf (instrPieces (.localGet (.id (Decompile.Convert.localName 0))))
    rw [localName_zero]; decide
  | 1, _ =>
    change ((bodyLine (.localGet (.id (Decompile.Convert.localName 1)))).render ++ "\n").toList =
      charsOf (instrPieces (.localGet (.id (Decompile.Convert.localName 1))))
    rw [localName_one]; decide

theorem op_chars (op : Target.NumOp Target.IntBinOp Target.FloatBinOp) :
    ((bodyLine (.binOp op)).render ++ "\n").toList = charsOf (instrPieces (.binOp op)) := by
  simp [bodyLine, Wat.plain, Wat.Line.render, instrPieces, charsOf, Piece.chars,
    List.replicate, Except.toOption, pure, Except.pure]

theorem body_chars (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, ((e.tcode t).flatMap fun i => ((bodyLine i).render ++ "\n").toList) =
      charsOf ((e.tcode t).flatMap instrPieces)
  | .param k => by
    simp only [OpTree.tcode, List.flatMap_cons, List.flatMap_nil, List.append_nil, leaf_chars k]
  | .bin o a b => by
    simp only [OpTree.tcode, List.flatMap_append, body_chars t a, body_chars t b,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, op_chars, charsOf]

theorem waxText_chars (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (waxText t e).toList = charsOf (allPieces t e) := by
  rw [waxText, toList_join_map, waxLines, List.flatMap_append, List.flatMap_append,
    header_chars, List.flatMap_map, body_chars]
  simp [allPieces, charsOf, Wat.Line.render, Piece.chars]

theorem WF_append : ∀ (a b : List Piece), WF a = true → WF b = true → a ≠ [] →
    (a.getLast?.map isWs) = some true → b ≠ [] → WF (a ++ b) = true
  | [p], b, ha, hb, _, hl, hbne => by
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hbne
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hl
    cases p <;> simp_all [WF, pairOK, isWs]
  | p :: q :: ps, b, ha, hb, _, hl, hbne => by
    simp only [WF, Bool.and_eq_true] at ha
    have := WF_append (q :: ps) b ha.2 hb (by simp) (by simpa using hl) hbne
    simp only [List.cons_append, WF, Bool.and_eq_true]
    exact ⟨ha.1, by simpa using this⟩

theorem instr_wf_leaf (k : Fin 2) :
    WF (instrPieces (.localGet (.id (Decompile.Convert.localName k.val)))) = true := by
  obtain ⟨n, hn⟩ := k
  match n, hn with
  | 0, _ =>
    change WF (instrPieces (.localGet (.id (Decompile.Convert.localName 0)))) = true
    rw [localName_zero]; decide
  | 1, _ =>
    change WF (instrPieces (.localGet (.id (Decompile.Convert.localName 1)))) = true
    rw [localName_one]; decide

theorem instr_wf_op (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    WF (instrPieces (.binOp (tnum t o))) = true := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem body_wf (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, WF ((e.tcode t).flatMap instrPieces) = true ∧
      (e.tcode t).flatMap instrPieces ≠ [] ∧
      ((e.tcode t).flatMap instrPieces).getLast?.map isWs = some true
  | .param k => by
    refine ⟨by simpa [OpTree.tcode] using instr_wf_leaf k, by simp [OpTree.tcode, instrPieces], ?_⟩
    simp [OpTree.tcode, instrPieces, isWs]
  | .bin o a b => by
    obtain ⟨wa, na, la⟩ := body_wf t a
    obtain ⟨wb, nb, lb⟩ := body_wf t b
    have wo := instr_wf_op t o
    simp only [OpTree.tcode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine ⟨WF_append _ _ (WF_append _ _ wa wb na la nb) wo (by simp [na]) (by
      rw [List.getLast?_append_of_ne_nil _ nb]; exact lb) (by simp [instrPieces]), by simp [na], ?_⟩
    simp [instrPieces, isWs]

theorem allPieces_wf (t : Silmaril.Wasm.IntType) (e : OpTree) : WF (allPieces t e) = true := by
  obtain ⟨wb, nb, lb⟩ := body_wf t e
  have wh : WF (headerPieces t) = true := by cases t <;> decide
  have lh : (headerPieces t).getLast?.map isWs = some true := by cases t <;> decide
  unfold allPieces
  refine WF_append _ _ (WF_append _ _ wh wb (by cases t <;> decide) lh nb) (by decide)
    (by simp [nb]) ?_ (by simp)
  rw [List.getLast?_append_of_ne_nil _ nb]; exact lb

/-! ## Tokens and bracketing -/

theorem tailToks_listOf (xs : List SExp) : tailToks (listOf xs) = elemToks xs := by
  induction xs with
  | nil => simp [listOf, tailToks, elemToks]
  | cons x xs ih => simp only [listOf, List.foldr_cons] at ih ⊢; simp [tailToks, ih, elemToks]

theorem toks_listOf (xs : List SExp) : toks (listOf xs) = .lp :: (elemToks xs ++ [.rp]) := by
  cases xs with
  | nil => simp [listOf, toks, elemToks]
  | cons x xs =>
    have := tailToks_listOf xs
    simp only [listOf, List.foldr_cons] at this ⊢
    simp [toks, this, elemToks]

theorem elemToks_append (a b : List SExp) : elemToks (a ++ b) = elemToks a ++ elemToks b := by
  simp [elemToks]

theorem header_toks (t : Silmaril.Wasm.IntType) :
    toksOf (headerPieces t) = toks (waxTypeTree t) ++ .lp :: elemToks (waxFuncHead t) := by
  cases t <;> decide

theorem leaf_toks (k : Fin 2) :
    toksOf (instrPieces (.localGet (.id (Decompile.Convert.localName k.val)))) =
      elemToks (instrAtoms (.localGet (.id (Decompile.Convert.localName k.val)))) := by
  obtain ⟨n, hn⟩ := k
  match n, hn with
  | 0, _ =>
    change toksOf (instrPieces (.localGet (.id (Decompile.Convert.localName 0)))) =
      elemToks (instrAtoms (.localGet (.id (Decompile.Convert.localName 0))))
    rw [localName_zero]; decide
  | 1, _ =>
    change toksOf (instrPieces (.localGet (.id (Decompile.Convert.localName 1)))) =
      elemToks (instrAtoms (.localGet (.id (Decompile.Convert.localName 1))))
    rw [localName_one]; decide

theorem op_toks (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    toksOf (instrPieces (.binOp (tnum t o))) = elemToks (instrAtoms (.binOp (tnum t o))) := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem body_toks (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, toksOf ((e.tcode t).flatMap instrPieces) = elemToks (waxBody t e)
  | .param k => by
    simpa [OpTree.tcode, waxBody, toksOf] using leaf_toks k
  | .bin o a b => by
    have ha := body_toks t a
    have hb := body_toks t b
    have ho := op_toks t o
    simp only [waxBody, toksOf, OpTree.tcode, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, elemToks_append] at ha hb ho ⊢
    rw [ha, hb, ho]

theorem allPieces_toks (t : Silmaril.Wasm.IntType) (e : OpTree) :
    toksOf (allPieces t e) = elemToks [waxTypeTree t, listOf (waxFuncHead t ++ waxBody t e)] := by
  have hb := body_toks t e
  simp only [toksOf] at hb
  simp only [allPieces, toksOf, List.flatMap_append, elemToks, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, toks_listOf]
  have hh := header_toks t
  simp only [toksOf] at hh
  rw [hh, hb]
  simp [elemToks, Piece.toks, List.append_assoc]

/-- Proper trees: atoms and proper lists of proper trees. -/
inductive Proper : SExp → Prop where
  | atom (a : Atom) : Proper (.atom a)
  | list {xs : List SExp} : (∀ x ∈ xs, Proper x) → Proper (listOf xs)

def BracketsAs (x : SExp) : Prop :=
  ∀ (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat),
    (∀ m ≥ M, treesGo m R = some (zs, out)) →
    ∀ m ≥ M + (toks x).length, treesGo m (toks x ++ R) = some (x :: zs, out)

theorem brackets_elems (xs : List SExp) (hx : ∀ x ∈ xs, BracketsAs x) :
    ∀ (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat),
      (∀ m ≥ M, treesGo m R = some (zs, out)) →
      ∀ m ≥ M + (elemToks xs).length, treesGo m (elemToks xs ++ R) = some (xs ++ zs, out) := by
  induction xs with
  | nil => intro R zs out M hR m hm; simpa [elemToks] using hR m (by simpa [elemToks] using hm)
  | cons e es ih =>
    intro R zs out M hR m hm
    have ih' := ih (fun x hx' => hx x (by simp [hx'])) R zs out M hR
    have := hx e (by simp) _ _ _ _ ih' m (by simp [elemToks] at hm ⊢; omega)
    simpa [elemToks, List.append_assoc] using this

theorem brackets {x : SExp} (h : Proper x) : BracketsAs x := by
  induction h with
  | atom a =>
    intro R zs out M hR m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [toks] at hm; omega⟩
    simp only [toks, List.singleton_append, treesGo, hR m' (by simp [toks] at hm; omega)]
    rfl
  | @list xs _ ih =>
    intro R zs out M hR m hm
    rw [toks_listOf] at hm ⊢
    simp only [List.length_cons, List.length_append] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hrp : ∀ m ≥ 1, treesGo m (.rp :: R) = some ([], .rp :: R) := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rfl
    have hin := brackets_elems xs ih (.rp :: R) [] (.rp :: R) 1 hrp m' (by omega)
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hin ⊢
    simp only [treesGo]
    rw [hin]
    simp [hR m' (by simp at hm; omega)]

theorem proper_atoms (xs : List SExp) (h : ∀ x ∈ xs, ∃ a, x = .atom a) : ∀ x ∈ xs, Proper x := by
  intro x hx
  obtain ⟨a, rfl⟩ := h x hx
  exact .atom a

theorem proper_typeTree (t : Silmaril.Wasm.IntType) : Proper (waxTypeTree t) := by
  refine .list ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · refine .list ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact .atom _
    · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rintro x (rfl | rfl | rfl) <;> exact .atom _)
    · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                      rintro x (rfl | rfl) <;> exact .atom _)

theorem proper_head (t : Silmaril.Wasm.IntType) : ∀ x ∈ waxFuncHead t, Proper x := by
  simp only [waxFuncHead, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact .atom _
  · exact .atom _
  · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro x (rfl | rfl) <;> exact .atom _)
  · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro x (rfl | rfl) <;> exact .atom _)
  · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro x (rfl | rfl | rfl) <;> exact .atom _)
  · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro x (rfl | rfl | rfl) <;> exact .atom _)
  · exact .list (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                    rintro x (rfl | rfl) <;> exact .atom _)

theorem instrAtoms_atoms (i : TInstr) : ∀ x ∈ instrAtoms i, ∃ a, x = .atom a := by
  unfold instrAtoms
  split
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact ⟨_, rfl⟩
  · intro x hx; simp at hx

theorem body_atoms (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∀ x ∈ waxBody t e, ∃ a, x = .atom a := by
  intro x hx
  simp only [waxBody, List.mem_flatMap] at hx
  obtain ⟨i, -, hi⟩ := hx
  exact instrAtoms_atoms i x hi

/-! ## The endpoint -/

theorem sexpWatExec_waxText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    sexpWatExec? .core3 (waxText t e) = some (waxTree t e) := by
  unfold sexpWatExec? lexExec?
  rw [waxText_chars]
  have hnil : ∀ m ≥ 1, lexGo .core3 m [] = some [] := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have hl := lex_pieces (allPieces t e) (allPieces_wf t e) [] [] 1 hnil
    ((charsOf (allPieces t e)).length + 1) (by simp; omega)
  rw [List.append_nil] at hl
  rw [hl, List.append_nil, allPieces_toks]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hp : ∀ x ∈ [waxTypeTree t, listOf (waxFuncHead t ++ waxBody t e)], Proper x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact proper_typeTree t
    · refine .list ?_
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact proper_head t x hx
      · exact proper_atoms _ (body_atoms t e) x hx
  have hgo : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems _ (fun x hx => brackets (hp x hx)) [] [] [] 1 hgo
    ((elemToks [waxTypeTree t, listOf (waxFuncHead t ++ waxBody t e)]).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

theorem sexpWatFullExec_waxText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    sexpWatFullExec? .core3 (waxText t e) = some (waxTree t e) :=
  sexpWatFullExec?_of_bytes (sexpWatByteExec?_of_original (sexpWatExec_waxText t e))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex
