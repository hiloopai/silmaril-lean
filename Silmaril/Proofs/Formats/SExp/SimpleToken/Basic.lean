module

public import Silmaril.Formats.SExp.SimpleToken.Defs

/-!
# Proofs for the simple Lisp tokenizer

The headline result is `tokenizes_reader`: on `Simple` input the reader-token
projection of the tokenizer's output is a declarative tokenization
(`DottedSExp.Tokenizes`) of the input, so (via `DottedSExp.parse?_iff_tokenizes`)
the dotted-S-expression parse depends only on the significant tokens.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.SExp.SimpleToken

open Silmaril.Formats Silmaril.Formats.SExpReader Silmaril.Formats.SExpLexical
open Silmaril.Formats.DottedSExp
open Silmaril.Formats.SimpleLispToken

/-! ## `takeToken` soundness (generic; reproved to avoid a cross-topic proof import) -/

theorem takeToken_sound {p : Char → Bool} : ∀ {cs w r : List Char},
    takeToken p cs = (w, r) → cs = w ++ r ∧ (∀ c ∈ w, p c = true) ∧
      ∀ c r', r = c :: r' → p c = false
  | [], w, r, h => by simp [takeToken] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | c :: cs, w, r, h => by
      simp only [takeToken] at h
      split at h
      · rename_i hc
        cases ht : takeToken p cs with
        | mk w' r' =>
            rw [ht] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2, h3⟩ := takeToken_sound ht
            refine ⟨by simp [h1], ?_, h3⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hc
            · exact h2 x hx
      · rename_i hc
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, by simp, ?_⟩
        intro x r' h; cases h; simpa using hc

/-! ## Atmosphere lemmas -/

theorem gap_of_all_space {xs : List Char} (h : ∀ c ∈ xs, isSpace c = true) : Gap xs := by
  induction xs with
  | nil => exact .nil
  | cons c cs ih => exact .space (h c (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem gap_append {a b : List Char} (ha : Gap a) (hb : Gap b) : Gap (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | space hc _ ih => exact .space hc ih
  | @comment body s hbody _ ih =>
      have e : (';' :: body ++ '\n' :: s) ++ b = ';' :: body ++ '\n' :: (s ++ b) := by simp
      rw [e]; exact .comment hbody ih

theorem trailing_prepend {a s : List Char} (ha : Gap a) (ht : Trailing s) :
    Trailing (a ++ s) := by
  cases ht with
  | gap g => exact .gap (gap_append ha g)
  | @comment a' body g hbody =>
      have e : a ++ (a' ++ ';' :: body) = (a ++ a') ++ ';' :: body := by simp
      rw [e]; exact .comment (gap_append ha g) hbody

theorem tokenizes_prepend {a s : List Char} {ts : List (Token SimpleLispToken.Atom Unit)}
    (ha : Gap a) (h : Tokenizes s ts) : Tokenizes (a ++ s) ts := by
  cases h with
  | done ht => exact .done (trailing_prepend ha ht)
  | @token a' w s' t ts hg hl hrest =>
      have e : a ++ (a' ++ w ++ s') = (a ++ a') ++ w ++ s' := by simp
      rw [e]; exact .token (gap_append ha hg) hl hrest

/-! ## `reader` projection -/

@[simp] theorem reader_nil : reader [] = [] := rfl

@[simp] theorem reader_ws (x : List Char) (ts : List Tok) :
    reader (Tok.ws x :: ts) = reader ts := by simp [reader, toReader, List.filterMap_cons]

@[simp] theorem reader_lparen (ts : List Tok) :
    reader (Tok.lparen :: ts) = Token.open none () true :: reader ts := by simp [reader, toReader]

@[simp] theorem reader_rparen (ts : List Tok) :
    reader (Tok.rparen :: ts) = Token.close () :: reader ts := by simp [reader, toReader]

@[simp] theorem reader_atom (cs : List Char) (ts : List Tok) :
    reader (Tok.atom cs :: ts) = Token.atom (.symbol (String.ofList cs)) :: reader ts := by
  simp [reader, toReader]

theorem reader_filterWhitespace : ∀ ts : List Tok, reader (filterWhitespace ts) = reader ts
  | [] => rfl
  | Tok.ws r :: ts => by
      have h : filterWhitespace (Tok.ws r :: ts) = filterWhitespace ts := by
        simp [filterWhitespace, Tok.isWhitespace]
      rw [h, reader_ws, reader_filterWhitespace ts]
  | Tok.lparen :: ts => by
      have h : filterWhitespace (Tok.lparen :: ts) = Tok.lparen :: filterWhitespace ts := by
        simp [filterWhitespace, Tok.isWhitespace]
      rw [h, reader_lparen, reader_lparen, reader_filterWhitespace ts]
  | Tok.rparen :: ts => by
      have h : filterWhitespace (Tok.rparen :: ts) = Tok.rparen :: filterWhitespace ts := by
        simp [filterWhitespace, Tok.isWhitespace]
      rw [h, reader_rparen, reader_rparen, reader_filterWhitespace ts]
  | Tok.atom cs :: ts => by
      have h : filterWhitespace (Tok.atom cs :: ts) = Tok.atom cs :: filterWhitespace ts := by
        simp [filterWhitespace, Tok.isWhitespace]
      rw [h, reader_atom, reader_atom, reader_filterWhitespace ts]

theorem reader_significant (s : List Char) : reader (significant s) = reader (tokenize s) :=
  reader_filterWhitespace (tokenize s)

/-! ## Unfolding the tokenizer -/

theorem tokenize_nil : tokenize [] = [] := by rw [tokenize]

theorem tokenize_ws {c : Char} {cs : List Char} (h : isSpace c = true) :
    tokenize (c :: cs) =
      Tok.ws (c :: (takeToken isSpace cs).1) :: tokenize (takeToken isSpace cs).2 := by
  rw [tokenize]; simp [h]

theorem tokenize_lparen {cs : List Char} :
    tokenize ('(' :: cs) = Tok.lparen :: tokenize cs := by
  rw [tokenize]; simp [show isSpace '(' = false from by decide]

theorem tokenize_rparen {cs : List Char} :
    tokenize (')' :: cs) = Tok.rparen :: tokenize cs := by
  rw [tokenize]; simp [show isSpace ')' = false from by decide]

theorem tokenize_atom {c : Char} {cs : List Char}
    (hsp : isSpace c = false) (hlp : c ≠ '(') (hrp : c ≠ ')') :
    tokenize (c :: cs) =
      Tok.atom (c :: (takeToken isAtomChar cs).1) :: tokenize (takeToken isAtomChar cs).2 := by
  rw [tokenize]; simp [hsp, hlp, hrp]

/-! ## The bridge to the dotted reader -/

theorem tokenizes_reader : ∀ s : List Char, (∀ c ∈ s, Simple c = true) →
    Tokenizes s (reader (tokenize s)) := by
  intro s
  induction s using SimpleLispToken.tokenize.induct with
  | case1 => intro _; rw [tokenize_nil]; exact .done (.gap .nil)
  | case2 c cs hsp ih =>
      intro hdom
      rw [tokenize_ws hsp, reader_ws]
      obtain ⟨hcat, hallw, _⟩ := takeToken_sound (Prod.mk.eta (p := takeToken isSpace cs)).symm
      have hsplit : c :: cs = (c :: (takeToken isSpace cs).1) ++ (takeToken isSpace cs).2 := by
        rw [List.cons_append, ← hcat]
      rw [hsplit]
      refine tokenizes_prepend (gap_of_all_space ?_) (ih ?_)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hsp
        · exact hallw x hx
      · intro x hx
        exact hdom x (by rw [hsplit]; exact List.mem_append_right _ hx)
  | case3 cs hsp ih =>
      intro hdom
      rw [tokenize_lparen, reader_lparen]
      exact .token (a := []) .nil .open (ih fun x hx => hdom x (List.mem_cons_of_mem _ hx))
  | case4 cs hsp hlp ih =>
      intro hdom
      rw [tokenize_rparen, reader_rparen]
      exact .token (a := []) .nil .close (ih fun x hx => hdom x (List.mem_cons_of_mem _ hx))
  | case5 c cs hsp hlp hrp ih =>
      intro hdom
      have hsp' : isSpace c = false := by simpa using hsp
      have hSimpleC : Simple c = true := hdom c (by simp)
      simp only [Simple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hSimpleC
      obtain ⟨⟨⟨hq, hsemi⟩, hbar⟩, hdotc⟩ := hSimpleC
      rw [tokenize_atom hsp' hlp hrp, reader_atom]
      obtain ⟨hcat, hallw, hbd⟩ := takeToken_sound (Prod.mk.eta (p := takeToken isAtomChar cs)).symm
      have hsplit : c :: cs = (c :: (takeToken isAtomChar cs).1) ++ (takeToken isAtomChar cs).2 := by
        rw [List.cons_append, ← hcat]
      rw [hsplit]
      have hcNotDelim : isDelimiter c = false := by
        simp [isDelimiter, hsp', hlp, hrp, hq, hsemi, hbar]
      refine .token (a := []) .nil (.bare ?_ ?_ ?_ ?_) (ih ?_)
      · exact List.cons_ne_nil _ _
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hcNotDelim
        · have ha := hallw x hx
          cases hd : isDelimiter x with
          | false => rfl
          | true => simp [isAtomChar, hd] at ha
      · intro hbad
        rw [List.cons.injEq] at hbad
        exact hdotc hbad.1
      · intro x r' hr'
        have hb := hbd x r' hr'
        have hxmem : x ∈ c :: cs := by
          rw [hsplit]
          exact List.mem_append_right _ (by rw [hr']; simp)
        have hxdot : x ≠ '.' := by
          have hx := hdom x hxmem
          simp only [Simple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hx
          exact hx.2
        cases hd : isDelimiter x with
        | true => rfl
        | false =>
            simp only [isAtomChar, hd, Bool.not_false, Bool.true_and] at hb
            exact absurd (by simpa using hb) hxdot
      · intro x hx
        exact hdom x (by rw [hsplit]; exact List.mem_append_right _ hx)

/-! ## Round trip (lossless preserving tokenizer) -/

theorem detokenize_tokenize : ∀ s : List Char, detokenize (tokenize s) = s := by
  intro s
  induction s using SimpleLispToken.tokenize.induct with
  | case1 => rw [tokenize_nil]; rfl
  | case2 c cs hsp ih =>
      rw [tokenize_ws hsp]
      obtain ⟨hcat, _, _⟩ := takeToken_sound (Prod.mk.eta (p := takeToken isSpace cs)).symm
      simp only [detokenize, List.map_cons, List.flatten_cons, Tok.chars] at ih ⊢
      rw [ih, List.cons_append]
      exact congrArg (c :: ·) hcat.symm
  | case3 cs hsp ih =>
      rw [tokenize_lparen]
      simp only [detokenize, List.map_cons, List.flatten_cons, Tok.chars,
        List.cons_append, List.nil_append] at ih ⊢
      rw [ih]
  | case4 cs hsp hlp ih =>
      rw [tokenize_rparen]
      simp only [detokenize, List.map_cons, List.flatten_cons, Tok.chars,
        List.cons_append, List.nil_append] at ih ⊢
      rw [ih]
  | case5 c cs hsp hlp hrp ih =>
      have hsp' : isSpace c = false := by simpa using hsp
      rw [tokenize_atom hsp' hlp hrp]
      obtain ⟨hcat, _, _⟩ := takeToken_sound (Prod.mk.eta (p := takeToken isAtomChar cs)).symm
      simp only [detokenize, List.map_cons, List.flatten_cons, Tok.chars] at ih ⊢
      rw [ih, List.cons_append]
      exact congrArg (c :: ·) hcat.symm

/-! ## Determinism of the reader lexer, and the parse-level corollaries -/

universe u v

/-- A lexer's emission to end-of-input is unique: `next` is a function, so the token string
produced before only atmosphere remains is determined by the input. -/
theorem emits_eof_functional {A : Type u} {C : Type} {σ : Type v} {L : Lexer A C σ}
    {s : σ} {ts₁ : List (Token A C)} {r₁ : σ} (h1 : L.Emits s ts₁ r₁) :
    ∀ {ts₂ : List (Token A C)} {r₂ : σ},
      L.Emits s ts₂ r₂ → (L.next r₁).isEof = true → (L.next r₂).isEof = true → ts₁ = ts₂ := by
  induction h1 with
  | nil s =>
      intro ts₂ r₂ h2 e1 e2
      cases h2 with
      | nil => rfl
      | cons hn _ => rw [hn] at e1; simp [Step.isEof] at e1
  | cons hn _ ih =>
      intro ts₂ r₂ h2 e1 e2
      cases h2 with
      | nil => rw [hn] at e2; simp [Step.isEof] at e2
      | cons hn2 h2' =>
          rw [hn] at hn2
          injection hn2 with ht hs
          subst ht; subst hs
          exact congrArg _ (ih h2' e1 e2)

theorem tokenizes_functional {s : List Char} {ts₁ ts₂ : List (Token SimpleLispToken.Atom Unit)}
    (h1 : Tokenizes s ts₁) (h2 : Tokenizes s ts₂) : ts₁ = ts₂ := by
  obtain ⟨r₁, he1, heof1⟩ := (DottedSExp.emits_iff_tokenizes s ts₁).2 h1
  obtain ⟨r₂, he2, heof2⟩ := (DottedSExp.emits_iff_tokenizes s ts₂).2 h2
  exact emits_eof_functional he1 he2 heof1 heof2

/-- **The parse is a function of the significant tokens.** On `Simple` input the dotted-reader
parse succeeds with `e` exactly when the phrase grammar derives `e` from the whitespace-filtered
tokens of the tokenizer. -/
theorem parse?_iff_gram (s : String) (hdom : ∀ c ∈ s.toList, Simple c = true)
    (e : DottedSExp.Datum) :
    DottedSExp.parse? s = some e ↔ Gram .datum (reader (tokenize s.toList)) e := by
  rw [DottedSExp.parse?_iff_tokenizes]
  constructor
  · rintro ⟨ts, htok, hg⟩
    rwa [tokenizes_functional htok (tokenizes_reader s.toList hdom)] at hg
  · intro hg
    exact ⟨reader (tokenize s.toList), tokenizes_reader s.toList hdom, hg⟩

/-- **Whitespace insensitivity.** Two `Simple` inputs with the same significant token stream
parse to the same result; whitespace runs and leading/trailing whitespace do not matter. -/
theorem parse?_congr (s t : String)
    (hs : ∀ c ∈ s.toList, Simple c = true) (ht : ∀ c ∈ t.toList, Simple c = true)
    (h : reader (tokenize s.toList) = reader (tokenize t.toList)) :
    DottedSExp.parse? s = DottedSExp.parse? t := by
  have key : ∀ e, DottedSExp.parse? s = some e ↔ DottedSExp.parse? t = some e := by
    intro e; rw [parse?_iff_gram s hs, parse?_iff_gram t ht, h]
  cases hs' : DottedSExp.parse? s with
  | none =>
      cases ht' : DottedSExp.parse? t with
      | none => rfl
      | some e => exact absurd ((key e).2 ht') (by simp [hs'])
  | some e => rw [(key e).1 hs']

end Silmaril.Proofs.Formats.SExp.SimpleToken
