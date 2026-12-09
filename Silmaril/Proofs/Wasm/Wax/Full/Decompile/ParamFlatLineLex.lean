module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxLex
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxText
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxLex

@[expose] public section

/-! # Proofs: flat lines of plain words, printed by Wax and read by the production lexer

Layout: `items` splits a space-joined run of plain words back into the words (`items_flat`), and
`fill` keeps them on one line when they fit the margin (`fill_flat`). Lexing: a line is the
pieces `␣^(2d) w₁ ␣ … ␣ wₙ ⏎`, well formed (`line_wf`), and a body's lines join by
`OpTreeWaxLex.WF_append`, so that `lex_pieces` reads them. Bracketing is `brackets_elems`.
The two family instantiations reuse `spelling_shape` / `spelling_wordOK` /
`spelling_classify` for constants.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open OpTreeWaxLex CTreeWaxText Render

/-! ## Layout: `items` and `fill` on flat words -/

theorem idChar_plain {c : Char} (h : IsIdChar c) : PlainChar c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem plainWord_chars {w : String} (h : PlainWord w) : ∀ c ∈ w.toList, PlainChar c :=
  fun c hc => idChar_plain (h.2 c hc)

theorem go_space (r cur : List Char) (hcur : cur ≠ []) :
    Wat.items.go (' ' :: r) 0 false false cur =
      [String.ofList cur.reverse] ++ Wat.items.go r 0 false false [] := by
  simp [Wat.items.go, hcur]

theorem items_go_flat : ∀ (ws : List String), ws ≠ [] → (∀ w ∈ ws, PlainWord w) →
    Wat.items.go (flatText ws).toList 0 false false [] = ws
  | [], h, _ => absurd rfl h
  | [w], _, hw => by
    have hpw := hw w (by simp)
    have := go_plain 0 w.toList [] [] (plainWord_chars hpw)
    simp only [List.append_nil] at this
    rw [show (flatText [w]).toList = w.toList from rfl, this,
      go_nil 0 _ (by simpa using hpw.1)]
    simp
  | w :: w' :: ws, _, hw => by
    have hpw := hw w (by simp)
    have ih := items_go_flat (w' :: ws) (by simp) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have e : (flatText (w :: w' :: ws)).toList =
        w.toList ++ (' ' :: (flatText (w' :: ws)).toList) := by
      simp [flatText, String.toList_append]
    rw [e, go_plain 0 w.toList _ [] (plainWord_chars hpw), List.append_nil,
      go_space _ _ (by simpa using hpw.1), ih]
    simp

theorem items_flat (ws : List String) (hne : ws ≠ []) (hw : ∀ w ∈ ws, PlainWord w) :
    Wat.items (flatText ws) = ws :=
  items_go_flat ws hne hw

/-- `flatText` as a head word followed by `" " ++ w` for each later word. -/
theorem flatText_cons (w : String) : ∀ ws : List String,
    flatText (w :: ws) = w ++ String.join (ws.map (" " ++ ·))
  | [] => by simp [flatText]
  | w' :: ws => by
    rw [show flatText (w :: w' :: ws) = w ++ " " ++ flatText (w' :: ws) from rfl,
      flatText_cons w' ws]
    simp [String.append_assoc]

theorem fill_go_flat (col : Nat) : ∀ (ys : List String) (done : List String) (cur : String),
    cur ≠ "" → col + (cur ++ String.join (ys.map (" " ++ ·))).length ≤ Wat.margin →
      Wat.fill.go col done cur ys = done ++ [cur ++ String.join (ys.map (" " ++ ·))]
  | [], done, cur, hcur, _ => by
    simp [Wat.fill.go, hcur]
  | y :: ys, done, cur, hcur, hlen => by
    have hfit : col + cur.length + 1 + y.length ≤ Wat.margin := by
      simp only [List.map_cons, String.join_cons, String.length_append] at hlen
      have : (" " : String).length = 1 := rfl
      omega
    have hne : (cur ++ " " ++ y) ≠ "" := by
      intro h
      have := congrArg String.length h
      simp only [String.length_append] at this
      have h1 : (" " : String).length = 1 := rfl
      have h2 : ("" : String).length = 0 := rfl
      omega
    have ih := fill_go_flat col ys done (cur ++ " " ++ y) hne (by
      simpa [String.append_assoc] using hlen)
    have hcur' : cur.isEmpty = false := by simpa [String.isEmpty_iff] using hcur
    simp only [Wat.fill.go, hcur', Bool.not_false, Bool.true_and, decide_eq_true hfit,
      ↓reduceIte]
    rw [ih]
    simp [String.append_assoc]

theorem fill_flat (col : Nat) (ws : List String) (hne : ws ≠ []) (hw : ∀ w ∈ ws, w ≠ "")
    (hlen : col + (flatText ws).length ≤ Wat.margin) : Wat.fill col ws = [flatText ws] := by
  obtain ⟨w, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hw0 : w ≠ "" := hw w (by simp)
  rw [flatText_cons] at hlen ⊢
  have hfirst : col + w.length ≤ Wat.margin := by
    simp only [String.length_append] at hlen; omega
  have e0 : ("" : String).isEmpty = true := rfl
  unfold Wat.fill
  simp only [Wat.fill.go, e0, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hfirst]
  rw [fill_go_flat col rest [] w hw0 hlen]
  simp

theorem plainWord_ne {w : String} (h : PlainWord w) : w ≠ "" := by
  intro e; subst e; exact h.1 rfl

/-- **One flat line**: a flat instruction is exactly one line, its words joined by spaces. -/
theorem instrLines_flat {d : Nat} {i : Target.TInstr} {ws : List String} (h : FlatAt d i ws) :
    Wat.instrLines d i = .ok [⟨d, flatText ws⟩] := by
  rw [h.shape, h.plain]
  simp only [bind, Except.bind, pure, Except.pure, Wat.fillLines,
    items_flat ws h.ne h.words,
    fill_flat (2 * d) ws h.ne (fun w hw => plainWord_ne (h.words w hw)) h.width]
  rfl

/-- **A flat body**: one line per instruction, at depth `d`. -/
theorem instrsLines_flat (d : Nat) (words : Target.TInstr → List String) :
    ∀ is : List Target.TInstr, (∀ i ∈ is, FlatAt d i (words i)) →
      Wat.instrsLines d is = .ok (is.map fun i => ⟨d, flatText (words i)⟩)
  | [], _ => rfl
  | i :: is, h => by
    have hi := instrLines_flat (h i (by simp))
    have ih := instrsLines_flat d words is (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [Wat.instrsLines, hi, ih, bind, Except.bind, pure, Except.pure, List.map_cons]
    rfl

/-! ## Lexing: flat lines as pieces -/

def wordPieces : List String → List Piece
  | [] => []
  | [w] => [.word w]
  | w :: ws => .word w :: .sp :: wordPieces ws

def linePieces (d : Nat) (ws : List String) : List Piece :=
  List.replicate (2 * d) .sp ++ wordPieces ws ++ [.nl]

theorem charsOf_replicate_sp (n : Nat) : charsOf (List.replicate n .sp) = List.replicate n ' ' := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, charsOf, Piece.chars] at ih ⊢; exact ih

theorem charsOf_wordPieces : ∀ ws : List String, charsOf (wordPieces ws) = (flatText ws).toList
  | [] => rfl
  | [w] => by simp [wordPieces, charsOf, Piece.chars, flatText]
  | w :: w' :: ws => by
    have ih := charsOf_wordPieces (w' :: ws)
    simp only [charsOf] at ih ⊢
    simp [wordPieces, Piece.chars, flatText, String.toList_append, ih]

theorem line_chars (d : Nat) (ws : List String) :
    ((⟨d, flatText ws⟩ : Wat.Line).render ++ "\n").toList = charsOf (linePieces d ws) := by
  have h1 := charsOf_replicate_sp (2 * d)
  have h2 := charsOf_wordPieces ws
  simp only [charsOf] at h1 h2
  simp [Wat.Line.render, linePieces, charsOf, Piece.chars, String.toList_append, h1, h2]

theorem toksOf_replicate_sp (n : Nat) : toksOf (List.replicate n .sp) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, toksOf, Piece.toks] at ih ⊢

theorem toksOf_wordPieces : ∀ ws : List String,
    toksOf (wordPieces ws) = ws.map fun w => Tok.atom (classify w.toList)
  | [] => rfl
  | [w] => by simp [wordPieces, toksOf, Piece.toks]
  | w :: w' :: ws => by
    have ih := toksOf_wordPieces (w' :: ws)
    simp only [toksOf] at ih ⊢
    simp [wordPieces, Piece.toks, ih]

theorem line_toks (d : Nat) (ws : List String) :
    toksOf (linePieces d ws) = ws.map fun w => Tok.atom (classify w.toList) := by
  have h1 := toksOf_replicate_sp (2 * d)
  have h2 := toksOf_wordPieces ws
  simp only [toksOf] at h1 h2
  simp [linePieces, toksOf, Piece.toks, h1, h2]

theorem plainWord_ok {w : String} (h : PlainWord w) : wordOK w = true :=
  decide_eq_true ⟨h.1, h.2⟩

theorem wf_words_nl : ∀ ws : List String, ws ≠ [] → (∀ w ∈ ws, PlainWord w) →
    WF (wordPieces ws ++ [.nl]) = true
  | [], h, _ => absurd rfl h
  | [w], _, hw => by
    simp [wordPieces, WF, pairOK, Piece.follows, isWs, plainWord_ok (hw w (by simp))]
  | w :: w' :: ws, _, hw => by
    have ih := wf_words_nl (w' :: ws) (by simp) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    obtain ⟨q, qs, hq⟩ : ∃ q qs, wordPieces (w' :: ws) ++ [Piece.nl] = q :: qs := by
      cases ws <;> exact ⟨_, _, rfl⟩
    have e : wordPieces (w :: w' :: ws) ++ [.nl] = .word w :: .sp :: (q :: qs) := by
      rw [← hq]; rfl
    rw [hq] at ih
    rw [e]
    simp [WF, pairOK, Piece.follows, plainWord_ok (hw w (by simp)), ih]

theorem wf_sps : ∀ (n : Nat) (ps : List Piece), ps ≠ [] → WF ps = true →
    WF (List.replicate n .sp ++ ps) = true
  | 0, ps, _, h => by simpa using h
  | n + 1, ps, hne, h => by
    have ih := wf_sps n ps hne h
    obtain ⟨q, qs, hq⟩ : ∃ q qs, List.replicate n Piece.sp ++ ps = q :: qs := by
      cases n with
      | zero => obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hne; exact ⟨q, qs, rfl⟩
      | succ k => exact ⟨_, _, rfl⟩
    rw [List.replicate_succ, List.cons_append, hq]
    rw [hq] at ih
    simp [WF, pairOK, ih]

theorem line_wf (d : Nat) (ws : List String) (hne : ws ≠ []) (hw : ∀ w ∈ ws, PlainWord w) :
    WF (linePieces d ws) = true := by
  unfold linePieces
  rw [List.append_assoc]
  exact wf_sps _ _ (by simp) (wf_words_nl ws hne hw)

theorem line_last (d : Nat) (ws : List String) :
    (linePieces d ws).getLast?.map isWs = some true := by
  simp [linePieces, isWs]

/-- The pieces of a flat body. -/
def bodyPieces (d : Nat) (words : Target.TInstr → List String) (is : List Target.TInstr) :
    List Piece :=
  is.flatMap fun i => linePieces d (words i)

theorem body_wf (d : Nat) (words : Target.TInstr → List String) :
    ∀ is : List Target.TInstr,
      (∀ i ∈ is, words i ≠ [] ∧ ∀ w ∈ words i, PlainWord w) →
      WF (bodyPieces d words is) = true
  | [], _ => rfl
  | i :: is, h => by
    have hi := h i (by simp)
    have ih := body_wf d words is (fun j hj => h j (List.mem_cons_of_mem _ hj))
    show WF (linePieces d (words i) ++ bodyPieces d words is) = true
    by_cases he : bodyPieces d words is = []
    · rw [he, List.append_nil]; exact line_wf d _ hi.1 hi.2
    · exact WF_append _ _ (line_wf d _ hi.1 hi.2) ih (by simp [linePieces])
        (line_last d _) he

theorem body_chars (d : Nat) (words : Target.TInstr → List String) (is : List Target.TInstr) :
    ((is.map fun i => (⟨d, flatText (words i)⟩ : Wat.Line)).flatMap
      fun l => (l.render ++ "\n").toList) = charsOf (bodyPieces d words is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.flatMap_cons, line_chars, ih, bodyPieces, charsOf,
      List.flatMap_append]

theorem body_toks (d : Nat) (words : Target.TInstr → List String) (is : List Target.TInstr) :
    toksOf (bodyPieces d words is) =
      is.flatMap fun i => (words i).map fun w => Tok.atom (classify w.toList) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have := line_toks d (words i)
    simp only [toksOf] at this ih ⊢
    simp only [bodyPieces, List.flatMap_cons, List.flatMap_append, this] at ih ⊢
    rw [ih]

/-! ## The rendered body: lexing and bracketing -/

theorem renderInstrs_flat (d : Nat) (words : Target.TInstr → List String)
    (is : List Target.TInstr) (h : ∀ i ∈ is, FlatAt d i (words i)) :
    Wat.renderInstrs is d = .ok (String.join
      (is.map fun i => (⟨d, flatText (words i)⟩ : Wat.Line).render ++ "\n")) := by
  simp only [Wat.renderInstrs, instrsLines_flat d words is h, bind, Except.bind, pure,
    Except.pure, List.map_map]
  rfl

theorem body_toks_elem (words : Target.TInstr → List String) (d : Nat)
    (is : List Target.TInstr) : toksOf (bodyPieces d words is) = elemToks (flatAtoms words is) := by
  rw [body_toks]
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, flatAtoms, elemToks_append] at ih ⊢
    rw [ih]
    congr 1
    induction words i with
    | nil => rfl
    | cons w ws ihw => simp [elemToks, Render.toks] at ihw ⊢; exact ihw

theorem lex_renderInstrs_flat (d : Nat) (words : Target.TInstr → List String)
    (is : List Target.TInstr) (h : ∀ i ∈ is, FlatAt d i (words i)) {s : String}
    (hs : Wat.renderInstrs is d = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length,
      lexGo .core3 m (s.toList ++ R) = some (elemToks (flatAtoms words is) ++ ts) := by
  rw [renderInstrs_flat d words is h] at hs
  cases hs
  have hc : (String.join
      (is.map fun i => (⟨d, flatText (words i)⟩ : Wat.Line).render ++ "\n")).toList =
        charsOf (bodyPieces d words is) := by
    rw [toList_join_map (fun i => (⟨d, flatText (words i)⟩ : Wat.Line).render ++ "\n"),
      ← body_chars, List.flatMap_map]
  intro m hm
  have hwf := body_wf d words is (fun i hi => ⟨(h i hi).ne, (h i hi).words⟩)
  rw [hc, ← body_toks_elem words d]
  refine lex_pieces _ hwf R ts M hR m ?_
  rw [← hc, String.length_toList]; exact hm

theorem trees_flatAtoms (words : Target.TInstr → List String) (is : List Target.TInstr)
    (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks (flatAtoms words is)).length,
      treesGo m (elemToks (flatAtoms words is) ++ R) = some (flatAtoms words is ++ zs, out) := by
  refine brackets_elems _ (fun x hx => brackets ?_) R zs out M hR
  simp only [flatAtoms, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, _, w, _, rfl⟩ := hx
  exact .atom _

/-! ## Straight-line instructions -/

theorem flatText_two (a b : String) : flatText [a, b] = a ++ " " ++ b := rfl

theorem flatAt_localGet (d : Nat) (x : Target.TIdx) (hw : PlainWord (Wat.idx x))
    (hl : 2 * d + 10 + (Wat.idx x).length ≤ Wat.margin) :
    FlatAt d (.localGet x) (straightWords (.localGet x)) where
  shape := rfl
  plain := by simp [Wat.plain, straightWords, flatText_two, pure,
    Except.pure]
  ne := by simp [straightWords]
  words := by
    simp only [straightWords, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact ⟨by decide, by decide⟩
    · exact hw
  width := by
    simp only [straightWords, flatText_two, String.length_append]
    have : ("local.get" : String).length = 9 := rfl
    have : (" " : String).length = 1 := rfl
    omega

theorem flatAt_binOp (d : Nat) (op : Target.NumOp Target.IntBinOp Target.FloatBinOp)
    (hw : PlainWord (Wat.binOp op)) (hl : 2 * d + (Wat.binOp op).length ≤ Wat.margin) :
    FlatAt d (.binOp op) (straightWords (.binOp op)) where
  shape := rfl
  plain := rfl
  ne := by simp [straightWords]
  words := by simpa [straightWords] using hw
  width := hl

theorem flatAt_tconst (d : Nat) (t : Silmaril.Wasm.IntType) (b : BitVec t.width)
    (hl : 2 * d + 31 ≤ Wat.margin) :
    FlatAt d (.const (tconst t b)) (straightWords (.const (tconst t b))) := by
  have hw : PlainWord (Decompile.Literal.intSpelling b) := by
    have h := CTreeWaxLex.spelling_wordOK b
    unfold wordOK at h
    exact of_decide_eq_true h
  obtain ⟨cs, hcs, -, -, hlen⟩ :=
    spelling_shape (by cases t <;> decide) (by cases t <;> decide) b
  have hsl : (Decompile.Literal.intSpelling b).length ≤ 21 := by
    rw [← String.length_toList, hcs]; exact hlen
  have h1 : (" " : String).length = 1 := rfl
  cases t
  · exact
    { shape := rfl
      plain := by simp [tconst, Wat.plain, Wat.const, straightWords, flatText_two,
        pure, Except.pure]
      ne := by simp [tconst, straightWords]
      words := by
        simp only [tconst, straightWords, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact ⟨by decide, by decide⟩
        · exact hw
      width := by
        simp only [tconst, straightWords, flatText_two, String.length_append]
        have : ("i32.const" : String).length = 9 := rfl
        omega }
  · exact
    { shape := rfl
      plain := by simp [tconst, Wat.plain, Wat.const, straightWords, flatText_two,
        pure, Except.pure]
      ne := by simp [tconst, straightWords]
      words := by
        simp only [tconst, straightWords, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact ⟨by decide, by decide⟩
        · exact hw
      width := by
        simp only [tconst, straightWords, flatText_two, String.length_append]
        have : ("i64.const" : String).length = 9 := rfl
        omega }

theorem leaf_word (k : Fin 2) :
    PlainWord (Wat.idx (.id (Decompile.Convert.localName k.val))) ∧
      (Wat.idx (.id (Decompile.Convert.localName k.val))).length = 4 := by
  match k with
  | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 2).val = 0 from rfl, localName_zero]; decide
  | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 2).val = 1 from rfl, localName_one]; decide

theorem op_word (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    PlainWord (Wat.binOp (tnum t o)) ∧ (Wat.binOp (tnum t o)).length ≤ 9 := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem flatAt_leaf (d : Nat) (hd : d ≤ 30) (k : Fin 2) :
    FlatAt d (.localGet (.id (Decompile.Convert.localName k.val)))
      (straightWords (.localGet (.id (Decompile.Convert.localName k.val)))) :=
  flatAt_localGet d _ (leaf_word k).1 (by rw [(leaf_word k).2]; simp [Wat.margin]; omega)

theorem flatAt_op (d : Nat) (hd : d ≤ 34) (t : Silmaril.Wasm.IntType)
    (o : Silmaril.Wasm.IntBinOp) :
    FlatAt d (.binOp (tnum t o)) (straightWords (.binOp (tnum t o))) :=
  flatAt_binOp d _ (op_word t o).1 (by have := (op_word t o).2; simp [Wat.margin]; omega)

/-! ## Two families -/

theorem flatAt_optree (d : Nat) (hd : d ≤ 23) (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, ∀ i ∈ e.tcode t, FlatAt d i (straightWords i)
  | .param k, i, hi => by
    simp only [OpTree.tcode, List.mem_singleton] at hi
    subst hi; exact flatAt_leaf d (by omega) k
  | .bin o a b, i, hi => by
    simp only [OpTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatAt_optree d hd t a i hi
    · exact flatAt_optree d hd t b i hi
    · exact flatAt_op d (by omega) t o

theorem flatAt_ctree (d : Nat) (hd : d ≤ 23) {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, ∀ i ∈ c.tcode, FlatAt d i (straightWords i)
  | .param k, i, hi => by
    simp only [CTree.tcode, List.mem_singleton] at hi
    subst hi; exact flatAt_leaf d (by omega) k
  | .lit b, i, hi => by
    simp only [CTree.tcode, List.mem_singleton] at hi
    subst hi; exact flatAt_tconst d t b (by simp [Wat.margin]; omega)
  | .bin o a b, i, hi => by
    simp only [CTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatAt_ctree d hd a i hi
    · exact flatAt_ctree d hd b i hi
    · exact flatAt_op d (by omega) t o

/-! ## Agreement with the families' existing atoms -/

theorem leaf_atoms (k : Fin 2) :
    (straightWords (.localGet (.id (Decompile.Convert.localName k.val)))).map
        (fun w => (.atom (classify w.toList) : SExpEncoding.SExp)) =
      [.atom (.sym "local.get"), .atom (.id (Decompile.Convert.localName k.val))] := by
  match k with
  | ⟨0, _⟩ => rw [show (⟨0, _⟩ : Fin 2).val = 0 from rfl, localName_zero]; rfl
  | ⟨1, _⟩ => rw [show (⟨1, _⟩ : Fin 2).val = 1 from rfl, localName_one]; rfl

theorem op_atoms (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    (straightWords (.binOp (tnum t o))).map
        (fun w => (.atom (classify w.toList) : SExpEncoding.SExp)) =
      [.atom (.sym (Wat.binOp (tnum t o)))] := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

theorem flatAtoms_optree (t : Silmaril.Wasm.IntType) :
    ∀ e : OpTree, flatAtoms straightWords (e.tcode t) = waxBody t e
  | .param k => by
    simp only [flatAtoms, waxBody, OpTree.tcode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, leaf_atoms k]
    rfl
  | .bin o a b => by
    have ha := flatAtoms_optree t a
    have hb := flatAtoms_optree t b
    simp only [flatAtoms, waxBody, OpTree.tcode, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at ha hb ⊢
    rw [ha, hb, op_atoms]
    rfl

theorem flatAtoms_ctree {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, flatAtoms straightWords c.tcode = c.srcToks
  | .param k => by
    simp only [flatAtoms, CTree.tcode, CTree.srcToks, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, leaf_atoms k]
  | .lit b => by
    have hc := CTreeWaxLex.spelling_classify b
    cases t <;> simp [flatAtoms, CTree.tcode, CTree.srcToks, tconst, straightWords, constKw, hc] <;>
      rfl
  | .bin o a b => by
    have ha := flatAtoms_ctree a
    have hb := flatAtoms_ctree b
    simp only [flatAtoms, CTree.tcode, CTree.srcToks, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at ha hb ⊢
    rw [ha, hb, op_atoms]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

/-! ## The two families' rendered bodies, at function-body indentation -/

theorem lex_renderInstrs_optree (t : Silmaril.Wasm.IntType) (e : OpTree) {s : String}
    (hs : Wat.renderInstrs (e.tcode t) 1 = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length,
      lexGo .core3 m (s.toList ++ R) = some (elemToks (waxBody t e) ++ ts) := by
  rw [← flatAtoms_optree t e]
  exact lex_renderInstrs_flat 1 straightWords _ (flatAt_optree 1 (by omega) t e) hs R ts M hR

theorem lex_renderInstrs_ctree {t : Silmaril.Wasm.IntType} (c : CTree t) {s : String}
    (hs : Wat.renderInstrs c.tcode 1 = .ok s) (R : Chars) (ts : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks c.srcToks ++ ts) := by
  rw [← flatAtoms_ctree c]
  exact lex_renderInstrs_flat 1 straightWords _ (flatAt_ctree 1 (by omega) c) hs R ts M hR

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex
