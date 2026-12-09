module

public import Silmaril.Formats.SExp.WatRender.Defs

public section

/-! # Read-back of printed WAT documents by the executable lexer and bracketer -/

namespace Silmaril.Proofs.Formats.SExp.WatRender

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpPrinter Silmaril.Formats.SExpEncoding.Wat.Render

/-! ## Single tokens -/

theorem followAtomB_safe {rest : Chars} (h : SafeNext rest) (b : Bool) :
    followAtomB .core3 b rest = true := by
  cases rest with
  | nil => rfl
  | cons c r =>
    have := h c rfl
    simp only [followAtomB, headOk, decide_eq_true_eq]
    rcases this with rfl | rfl | rfl <;> decide
theorem idRun_append {cs rest : Chars} (h : ∀ c ∈ cs, IsIdChar c)
    (hr : ∀ c, rest.head? = some c → ¬ IsIdChar c) : idRun (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c r => simp [idRun, hr c rfl]
  | cons c cs ih =>
    simp only [List.cons_append, idRun, h c (by simp), ↓reduceIte,
      ih (fun d hd => h d (by simp [hd]))]

theorem safe_notId {rest : Chars} (h : SafeNext rest) : ∀ c, rest.head? = some c → ¬ IsIdChar c := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl <;> decide

/-- A `Tidchar` run followed by a safe character lexes as one classified atom. -/
theorem lexGo_run {c : Char} {cs rest : Chars} (n : Nat) (hc : IsIdChar c) (h : ∀ d ∈ cs, IsIdChar d)
    (hr : SafeNext rest) :
    lexGo .core3 (n + 1) (c :: cs ++ rest) =
      (Tok.atom (classify (c :: cs)) :: ·) <$> lexGo .core3 n rest := by
  have hs : ¬ IsSpaceChar c := by
    intro hs; rcases hs with rfl | rfl | rfl | rfl <;> simp [IsIdChar] at hc
  have hsemi : c ≠ ';' := by rintro rfl; simp [IsIdChar] at hc
  have hlp : c ≠ '(' := by rintro rfl; simp [IsIdChar] at hc
  have hrp : c ≠ ')' := by rintro rfl; simp [IsIdChar] at hc
  have hq : c ≠ '"' := by rintro rfl; simp [IsIdChar] at hc
  rw [List.cons_append]
  simp only [lexGo, hs, hsemi, hlp, hrp, hq, hc, false_and, ↓reduceIte,
    idRun_append h (safe_notId hr), followAtomB_safe hr]

/-- A plain string literal followed by a safe character lexes as one string atom. -/
theorem lexGo_str {cs rest : Chars} (n : Nat) (h : ∀ d ∈ cs, PlainStrChar d)
    (hl : (cs.flatMap String.utf8EncodeChar).length < 2 ^ 32) (hr : SafeNext rest) :
    lexGo .core3 (n + 1) ('"' :: cs ++ '"' :: rest) =
      (Tok.atom (.str (cs.flatMap String.utf8EncodeChar)) :: ·) <$> lexGo .core3 n rest := by
  have hb : strBody? (cs ++ '"' :: rest) = some (cs, rest) := by
    induction cs with
    | nil => simp [strBody?]
    | cons c cs ih =>
      have hc := h c (by simp)
      have hq : c ≠ '"' := hc.2.2.1
      simp [strBody?, hq, hc, ih (fun d hd => h d (by simp [hd])) (by
        simp only [List.flatMap_cons, List.length_append] at hl; omega)]
  simp [lexGo, IsSpaceChar, hb, followAtomB_safe hr]
  intro h'
  simp at hl
  omega

/-! ## Trees -/

variable (f : Atom → String)

theorem pr_atom (a : Atom) : pr f (.atom a) = (f a).toList := by simp [pr, printSExp2With]
theorem pr_nil : pr f .nil = ['(', ')'] := by simp [pr, printSExp2With]
theorem printTail_listOf (xs : List SExp) :
    (printTailWith f (listOf xs)).toList = tailChars f xs := by
  induction xs with
  | nil => simp [printTailWith, tailChars]
  | cons x xs ih => simp [listOf] at ih ⊢; simp [printTailWith, tailChars, ih, pr]

theorem pr_cons (x : SExp) (xs : List SExp) :
    pr f (listOf (x :: xs)) = '(' :: (pr f x ++ tailChars f xs ++ [')']) := by
  have := printTail_listOf f xs
  simp only [listOf, List.foldr_cons] at this ⊢
  simp [pr, printSExp2With, this]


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

theorem pr_ne_nil {x : SExp} (h : Printable f x) : pr f x ≠ [] := by
  cases h with
  | atom ha => rw [pr_atom]; exact ha.1
  | @list xs _ _ =>
    cases xs with
    | nil => simp [listOf, pr_nil]
    | cons x xs => rw [pr_cons]; simp

theorem safe_tail (xs : List SExp) {R : Chars} (h : SafeNext R) : SafeNext (tailChars f xs ++ R) := by
  cases xs with
  | nil => simpa [tailChars] using h
  | cons x xs => intro c hc; simp [tailChars] at hc; simp [← hc]

/-- Lexing a printed tree. -/
def LexesAs (x : SExp) : Prop :=
  ∀ (R : Chars) (ts : List Tok) (M : Nat), SafeNext R → (∀ m ≥ M, lexGo .core3 m R = some ts) →
    ∀ m ≥ M + (pr f x).length, lexGo .core3 m (pr f x ++ R) = some (toks x ++ ts)

theorem lexes_tail (xs : List SExp) (hx : ∀ x ∈ xs, LexesAs f x) :
    ∀ (R : Chars) (ts : List Tok) (M : Nat), SafeNext R → (∀ m ≥ M, lexGo .core3 m R = some ts) →
      ∀ m ≥ M + (tailChars f xs).length,
        lexGo .core3 m (tailChars f xs ++ R) = some (elemToks xs ++ ts) := by
  induction xs with
  | nil => intro R ts M _ hR m hm; simpa [tailChars, elemToks] using hR m (by simpa [tailChars] using hm)
  | cons e es ih =>
    intro R ts M hs hR m hm
    have ih' := ih (fun x hx' => hx x (by simp [hx'])) R ts M hs hR
    have he := hx e (by simp) (tailChars f es ++ R) (elemToks es ++ ts)
      (M + (tailChars f es).length) (safe_tail f es hs) ih'
    simp only [tailChars, List.map_cons, List.flatten_cons, List.length_append,
      List.length_cons] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := he m' (by simp only [tailChars] at *; omega)
    simp only [tailChars, List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
      elemToks] at this ⊢
    rw [lexGo_space, this]

theorem lexes {x : SExp} (h : Printable f x) : LexesAs f x := by
  induction h with
  | @atom a ha =>
    intro R ts M hs hR m hm
    rw [pr_atom] at hm ⊢
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := List.length_pos_of_ne_nil ha.1; omega⟩
    have := List.length_pos_of_ne_nil ha.1
    rw [ha.2 m' R hs, hR m' (by omega)]
    rfl
  | @list xs hxs hhead ih =>
    intro R ts M hs hR m hm
    cases xs with
    | nil =>
      simp only [listOf, List.foldr_nil, pr_nil, List.length_cons, List.length_nil] at hm ⊢
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [List.cons_append, lexGo_lp _ _ (by simp) (by simp), List.cons_append,
        lexGo_rp, List.nil_append, hR m' (by omega)]
      simp [toks]
    | cons x xs =>
      rw [pr_cons] at hm ⊢
      have hrp : ∀ m ≥ M + 1, lexGo .core3 m (')' :: R) = some (.rp :: ts) := by
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [lexGo_rp, hR m' (by omega)]; rfl
      have ht := lexes_tail f xs (fun y hy => ih y (by simp [hy])) (')' :: R) (.rp :: ts) (M + 1)
        (by intro c hc; cases hc; simp) hrp
      have hx := ih x (by simp) (tailChars f xs ++ ')' :: R) (elemToks xs ++ .rp :: ts)
        (M + 1 + (tailChars f xs).length) (safe_tail f xs (by intro c hc; cases hc; simp)) ht
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil (pr_ne_nil f (hxs x (by simp)))
      obtain ⟨h1, h2⟩ := hhead x rfl
      simp only [List.length_cons, List.length_append] at hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hx' := hx m' (by simp; omega)
      rw [List.cons_append, lexGo_lp]
      · simp only [List.append_assoc, List.singleton_append] at hx' ⊢
        rw [hx', toks_listOf]
        simp [elemToks]
      · rw [hcs] at h1; simpa [hcs] using h1
      · rw [hcs] at h2; simpa [hcs] using h2

/-- Bracketing a tree's tokens. -/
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

theorem brackets {x : SExp} (h : Printable f x) : BracketsAs x := by
  induction h with
  | @atom a _ =>
    intro R zs out M hR m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [toks] at hm; omega⟩
    simp only [toks, List.singleton_append, treesGo, hR m' (by simp [toks] at hm; omega)]
    rfl
  | @list xs _ _ ih =>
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

theorem docChars_eq (trees : List SExp) :
    (String.intercalate "\n" (trees.map (printSExp2With f))).toList = docChars f trees := by
  match trees with
  | [] => simp [docChars]
  | [x] => simp [docChars, pr]
  | x :: y :: r =>
    have := docChars_eq (y :: r)
    simp only [List.map_cons, String.intercalate_cons_cons] at this ⊢
    simp [docChars, pr, this]

theorem lex_doc (trees : List SExp) (h : ∀ x ∈ trees, Printable f x) :
    ∀ m ≥ 1 + (docChars f trees).length,
      lexGo .core3 m (docChars f trees) = some (elemToks trees) := by
  match trees with
  | [] =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  | [x] =>
    intro m hm
    have := lexes f (h x (by simp)) [] [] 1 (by intro c hc; simp at hc)
      (fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rfl) m
      (by simp [docChars] at hm; omega)
    simpa [docChars, elemToks] using this
  | x :: y :: r =>
    intro m hm
    have ih := lex_doc (y :: r) (fun z hz => h z (by simp_all))
    have hnl : ∀ m ≥ 2 + (docChars f (y :: r)).length,
        lexGo .core3 m ('\n' :: docChars f (y :: r)) = some (elemToks (y :: r)) := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [lexGo_newline, ih k (by omega)]
    have := lexes f (h x (by simp)) _ _ _ (by intro c hc; cases hc; simp) hnl m
      (by simp [docChars] at hm ⊢; omega)
    simpa [docChars, elemToks] using this

/-- **Completeness of the checked renderer's lexical check** (generic atom printer). -/
theorem sexpWatExec_doc (trees : List SExp) (h : ∀ x ∈ trees, Printable f x) :
    sexpWatExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) =
      some (listOf trees) := by
  unfold sexpWatExec? lexExec?
  rw [docChars_eq, lex_doc f trees h _ (by omega)]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hnil : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := brackets_elems trees (fun x hx => brackets f (h x hx)) [] [] [] 1 hnil
    ((elemToks trees).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

end Silmaril.Proofs.Formats.SExp.WatRender
