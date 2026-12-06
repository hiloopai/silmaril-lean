module

public import Silmaril.Formats.SExp.WatRender.Bytes.Defs
public import Silmaril.Proofs.Formats.SExp.WatRender
public import Silmaril.Formats.SExp.EncodingWat

public section

/-! # Read-back of printed WAT documents by the byte-escape lexer and bracketer

The lexing half mirrors `Proofs/Formats/SExp/WatRender.lean` with `lexGoBytes` in place of
`lexGo`; the lexer-independent lemmas (characters of printed trees, bracketing) are reused from
there. `sexpWatByteExec?` first tries the original lexer: if that succeeds, the result denotes
the text under `sexpWat`, as does the byte-lexer reading, and `sexpWat_functional` makes the two
equal.
-/

namespace Silmaril.Proofs.Formats.SExp.WatRender.Bytes

open Silmaril Silmaril.Formats Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpPrinter Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Proofs.Formats.SExp.WatRender

/-! ## Single tokens -/

/-- A `Tidchar` run followed by a safe character lexes as one classified atom. -/
theorem lexGoBytes_run {c : Char} {cs rest : Chars} (n : Nat) (hc : IsIdChar c)
    (h : ∀ d ∈ cs, IsIdChar d) (hr : SafeNext rest) :
    lexGoBytes .core3 (n + 1) (c :: cs ++ rest) =
      (Tok.atom (classify (c :: cs)) :: ·) <$> lexGoBytes .core3 n rest := by
  have hs : ¬ IsSpaceChar c := by
    intro hs; rcases hs with rfl | rfl | rfl | rfl <;> simp [IsIdChar] at hc
  have hsemi : c ≠ ';' := by rintro rfl; simp [IsIdChar] at hc
  have hlp : c ≠ '(' := by rintro rfl; simp [IsIdChar] at hc
  have hrp : c ≠ ')' := by rintro rfl; simp [IsIdChar] at hc
  have hq : c ≠ '"' := by rintro rfl; simp [IsIdChar] at hc
  rw [List.cons_append]
  simp only [lexGoBytes, hs, hsemi, hlp, hrp, hq, hc, false_and, ↓reduceIte,
    idRun_append h (safe_notId hr), followAtomB_safe hr]

/-- A string literal whose body `byteStrBody?` decodes to `bytes`, followed by a safe character,
lexes as the single string atom `bytes`. -/
theorem lexGoBytes_str {cs b rest : Chars} {bytes : List UInt8} (n : Nat)
    (hb : byteStrBody? cs = some (b, bytes, rest)) (hl : bytes.length < 2 ^ 32)
    (hr : SafeNext rest) :
    lexGoBytes .core3 (n + 1) ('"' :: cs) =
      (Tok.atom (.str bytes) :: ·) <$> lexGoBytes .core3 n rest := by
  simp [lexGoBytes, IsSpaceChar, hb, followAtomB_safe hr]
  intro h'
  omega

/-- One escape step of the string-body decoder: `\` and two hexadecimal digits are exactly the
byte `16 * hexVal h₁ + hexVal h₂`. -/
theorem byteStrBody?_escape {h₁ h₂ : Char} (r : Chars) (hh : IsHexDigit h₁ ∧ IsHexDigit h₂) :
    byteStrBody? ('\\' :: h₁ :: h₂ :: r) = (byteStrBody? r).map fun br =>
      ('\\' :: h₁ :: h₂ :: br.1, UInt8.ofNat (16 * hexVal h₁ + hexVal h₂) :: br.2.1, br.2.2) := by
  rw [byteStrBody?]
  simp [hh]

/-- One plain step of the string-body decoder: a plain character is its UTF-8 bytes. -/
theorem byteStrBody?_plain {c : Char} (r : Chars) (hc : PlainStrChar c) :
    byteStrBody? (c :: r) = (byteStrBody? r).map fun br =>
      (c :: br.1, String.utf8EncodeChar c ++ br.2.1, br.2.2) := by
  have hq : c ≠ '"' := hc.2.2.1
  have hb : c ≠ '\\' := hc.2.2.2
  conv_lhs => unfold byteStrBody?
  simp only [hq, hb, hc, ↓reduceIte]

/-- The closing quote ends the string body. -/
theorem byteStrBody?_quote (r : Chars) : byteStrBody? ('"' :: r) = some ([], [], r) := by
  unfold byteStrBody?
  simp

/-! ## Trees -/

variable (f : Atom → String)

theorem lexGoBytes_space (n : Nat) (rest : Chars) :
    lexGoBytes .core3 (n + 1) (' ' :: rest) = lexGoBytes .core3 n rest := by
  simp [lexGoBytes, IsSpaceChar]

theorem lexGoBytes_newline (n : Nat) (rest : Chars) :
    lexGoBytes .core3 (n + 1) ('\n' :: rest) = lexGoBytes .core3 n rest := by
  simp [lexGoBytes, IsSpaceChar]

theorem lexGoBytes_rp (n : Nat) (rest : Chars) :
    lexGoBytes .core3 (n + 1) (')' :: rest) = (Tok.rp :: ·) <$> lexGoBytes .core3 n rest := by
  simp [lexGoBytes, IsSpaceChar]

theorem lexGoBytes_lp (n : Nat) (rest : Chars) (h1 : rest.head? ≠ some ';')
    (h2 : rest.head? ≠ some '@') :
    lexGoBytes .core3 (n + 1) ('(' :: rest) = (Tok.lp :: ·) <$> lexGoBytes .core3 n rest := by
  simp [lexGoBytes, IsSpaceChar, h1, h2]

theorem pr_ne_nil_bytes {x : SExp} (h : PrintableBytes f x) : pr f x ≠ [] := by
  cases h with
  | atom ha => rw [pr_atom]; exact ha.1
  | @list xs _ _ =>
    cases xs with
    | nil => simp [listOf, pr_nil]
    | cons x xs => rw [pr_cons]; simp

/-- Lexing a printed tree with the byte-escape lexer. -/
def LexesAsBytes (x : SExp) : Prop :=
  ∀ (R : Chars) (ts : List Tok) (M : Nat), SafeNext R →
    (∀ m ≥ M, lexGoBytes .core3 m R = some ts) →
    ∀ m ≥ M + (pr f x).length, lexGoBytes .core3 m (pr f x ++ R) = some (toks x ++ ts)

theorem lexesBytes_tail (xs : List SExp) (hx : ∀ x ∈ xs, LexesAsBytes f x) :
    ∀ (R : Chars) (ts : List Tok) (M : Nat), SafeNext R →
      (∀ m ≥ M, lexGoBytes .core3 m R = some ts) →
      ∀ m ≥ M + (tailChars f xs).length,
        lexGoBytes .core3 m (tailChars f xs ++ R) = some (elemToks xs ++ ts) := by
  induction xs with
  | nil =>
    intro R ts M _ hR m hm
    simpa [tailChars, elemToks] using hR m (by simpa [tailChars] using hm)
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
    rw [lexGoBytes_space, this]

theorem lexesBytes {x : SExp} (h : PrintableBytes f x) : LexesAsBytes f x := by
  induction h with
  | @atom a ha =>
    intro R ts M hs hR m hm
    rw [pr_atom] at hm ⊢
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 :=
      ⟨m - 1, by have := List.length_pos_of_ne_nil ha.1; omega⟩
    have := List.length_pos_of_ne_nil ha.1
    rw [ha.2 m' R hs, hR m' (by omega)]
    rfl
  | @list xs hxs hhead ih =>
    intro R ts M hs hR m hm
    cases xs with
    | nil =>
      simp only [listOf, List.foldr_nil, pr_nil, List.length_cons, List.length_nil] at hm ⊢
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [List.cons_append, lexGoBytes_lp _ _ (by simp) (by simp), List.cons_append,
        lexGoBytes_rp, List.nil_append, hR m' (by omega)]
      simp [toks]
    | cons x xs =>
      rw [pr_cons] at hm ⊢
      have hrp : ∀ m ≥ M + 1, lexGoBytes .core3 m (')' :: R) = some (.rp :: ts) := by
        intro m hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [lexGoBytes_rp, hR m' (by omega)]; rfl
      have ht := lexesBytes_tail f xs (fun y hy => ih y (by simp [hy])) (')' :: R) (.rp :: ts)
        (M + 1) (by intro c hc; cases hc; simp) hrp
      have hx := ih x (by simp) (tailChars f xs ++ ')' :: R) (elemToks xs ++ .rp :: ts)
        (M + 1 + (tailChars f xs).length) (safe_tail f xs (by intro c hc; cases hc; simp)) ht
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil (pr_ne_nil_bytes f (hxs x (by simp)))
      obtain ⟨h1, h2⟩ := hhead x rfl
      simp only [List.length_cons, List.length_append] at hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hx' := hx m' (by simp; omega)
      rw [List.cons_append, lexGoBytes_lp]
      · simp only [List.append_assoc, List.singleton_append] at hx' ⊢
        rw [hx', toks_listOf]
        simp [elemToks]
      · rw [hcs] at h1; simpa [hcs] using h1
      · rw [hcs] at h2; simpa [hcs] using h2

/-- Bracketing a tree's tokens (a local copy of the lexer-independent `BracketsAs`). -/
def BracketsAsB (x : SExp) : Prop :=
  ∀ (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat),
    (∀ m ≥ M, treesGo m R = some (zs, out)) →
    ∀ m ≥ M + (toks x).length, treesGo m (toks x ++ R) = some (x :: zs, out)

theorem bracketsB_elems (xs : List SExp) (hx : ∀ x ∈ xs, BracketsAsB x) :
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

theorem bracketsBytes {x : SExp} (h : PrintableBytes f x) : BracketsAsB x := by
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
    have hin := bracketsB_elems xs ih (.rp :: R) [] (.rp :: R) 1 hrp m' (by omega)
    simp only [List.cons_append, List.append_assoc, List.nil_append] at hin ⊢
    simp only [treesGo]
    rw [hin]
    simp [hR m' (by simp at hm; omega)]

theorem lexBytes_doc (trees : List SExp) (h : ∀ x ∈ trees, PrintableBytes f x) :
    ∀ m ≥ 1 + (docChars f trees).length,
      lexGoBytes .core3 m (docChars f trees) = some (elemToks trees) := by
  match trees with
  | [] =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  | [x] =>
    intro m hm
    have := lexesBytes f (h x (by simp)) [] [] 1 (by intro c hc; simp at hc)
      (fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; rfl) m
      (by simp [docChars] at hm; omega)
    simpa [docChars, elemToks] using this
  | x :: y :: r =>
    intro m hm
    have ih := lexBytes_doc (y :: r) (fun z hz => h z (by simp_all))
    have hnl : ∀ m ≥ 2 + (docChars f (y :: r)).length,
        lexGoBytes .core3 m ('\n' :: docChars f (y :: r)) = some (elemToks (y :: r)) := by
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [lexGoBytes_newline, ih k (by omega)]
    have := lexesBytes f (h x (by simp)) _ _ _ (by intro c hc; cases hc; simp) hnl m
      (by simp [docChars] at hm ⊢; omega)
    simpa [docChars, elemToks] using this

/-- The byte-lexer path alone reads a printed document back as `doc trees`. -/
theorem byteLexer_doc (trees : List SExp) (h : ∀ x ∈ trees, PrintableBytes f x) :
    (lexGoBytes .core3
        ((String.intercalate "\n" (trees.map (printSExp2With f))).toList.length + 1)
        (String.intercalate "\n" (trees.map (printSExp2With f))).toList).bind bracketExec? =
      some (listOf trees) := by
  rw [docChars_eq, lexBytes_doc f trees h _ (by omega)]
  simp only [Option.bind_some, bracketExec?, treesExec?]
  have hnil : ∀ m ≥ 1, treesGo m [] = some ([], []) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rfl
  have := bracketsB_elems trees (fun x hx => bracketsBytes f (h x hx)) [] [] [] 1 hnil
    ((elemToks trees).length + 1) (by omega)
  simp only [List.append_nil] at this
  rw [this]
  rfl

/-- **Completeness of the byte-escape lexical check** (generic atom printer). If the original
lexer succeeds first, grammar uniqueness forces the same document. -/
theorem sexpWatByteExec_doc (trees : List SExp) (h : ∀ x ∈ trees, PrintableBytes f x) :
    sexpWatByteExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) =
      some (listOf trees) := by
  have hb := byteLexer_doc f trees h
  unfold sexpWatByteExec?
  cases horig : sexpWatExec? .core3 (String.intercalate "\n" (trees.map (printSExp2With f))) with
  | none => simpa using hb
  | some t =>
    simp only [Option.some.injEq]
    have h1 := sexpWat_of_exec horig
    have h2 : sexpWat .core3 (String.intercalate "\n" (trees.map (printSExp2With f)))
        (listOf trees) := by
      cases hl : lexGoBytes .core3
          ((String.intercalate "\n" (trees.map (printSExp2With f))).toList.length + 1)
          (String.intercalate "\n" (trees.map (printSExp2With f))).toList with
      | none => rw [hl] at hb; simp at hb
      | some tokens =>
        rw [hl] at hb
        simp only [Option.bind_some] at hb
        exact ⟨tokens, lexGoBytes_sound _ _ _ _ hl, bracketExec?_sound hb⟩
    exact sexpWat_functional .core3 h1 h2

end Silmaril.Proofs.Formats.SExp.WatRender.Bytes
