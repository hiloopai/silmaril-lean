module

public import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs

/-! # Proofs: the legacy-parser law on the canonical token profile

See `Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms` for the statements. The sections are:
the full lexer's longest-match `best` (`PF`…`PF8`), its `step`/`run` over a canonical spelling
(`PR`, `PS`, `PRun`), the fragment lexer's `longestWord`/`step`/`tokens` (`FG`…`FX`), strict
UTF-8 on ASCII (`DU`), and the assembled lexer and reduction theorems (`TOP`, `RED`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile
open Silmaril.Wasm.Wax.Full.Lex

namespace PF

/-- The fold step of `best`. -/
def bstep (cs : Array Char) (i : Nat) (acc : Option (Rule × Nat)) (r : Rule) : Option (Rule × Nat) :=
  match ruleMatch cs i r, acc with
  | some n, none => some (r, n)
  | some n, some (_, m) => if n > m then some (r, n) else acc
  | none, _ => acc

theorem best_eq (cs : Array Char) (i : Nat) : best cs i = rules.foldl (bstep cs i) none := rfl

/-- Below `n0`: the accumulator is empty or holds a strictly shorter match. -/
def Below (n0 : Nat) : Option (Rule × Nat) → Prop
  | none => True
  | some (_, m) => m < n0

theorem fold_pre (cs : Array Char) (i n0 : Nat) : ∀ (pre : List Rule) (acc : Option (Rule × Nat)),
    Below n0 acc → (∀ r ∈ pre, ∀ m, ruleMatch cs i r = some m → m < n0) →
    Below n0 (pre.foldl (bstep cs i) acc)
  | [], acc, h, _ => h
  | r :: rs, acc, h, hr => by
    apply fold_pre cs i n0 rs
    · unfold bstep
      cases hm : ruleMatch cs i r with
      | none => cases acc <;> simpa using h
      | some n =>
        have := hr r (by simp) n hm
        cases acc with
        | none => simp [Below, this]
        | some p => obtain ⟨r', m⟩ := p; simp only; split <;> simp_all [Below]
    · intro r' h' m hm; exact hr r' (by simp [h']) m hm

theorem fold_post (cs : Array Char) (i : Nat) (r0 : Rule) (n0 : Nat) : ∀ (post : List Rule),
    (∀ r ∈ post, ∀ m, ruleMatch cs i r = some m → m ≤ n0) →
    post.foldl (bstep cs i) (some (r0, n0)) = some (r0, n0)
  | [], _ => rfl
  | r :: rs, hr => by
    simp only [List.foldl_cons]
    have : bstep cs i (some (r0, n0)) r = some (r0, n0) := by
      unfold bstep
      cases hm : ruleMatch cs i r with
      | none => rfl
      | some n => have := hr r (by simp) n hm; simp only; simp; omega
    rw [this]
    exact fold_post cs i r0 n0 rs (fun r' h' m hm => hr r' (by simp [h']) m hm)

theorem best_of_split {cs : Array Char} {i : Nat} {pre post : List Rule} {r0 : Rule} {n0 : Nat}
    (hsplit : rules = pre ++ r0 :: post) (h0 : ruleMatch cs i r0 = some n0)
    (hpre : ∀ r ∈ pre, ∀ m, ruleMatch cs i r = some m → m < n0)
    (hpost : ∀ r ∈ post, ∀ m, ruleMatch cs i r = some m → m ≤ n0) :
    best cs i = some (r0, n0) := by
  rw [best_eq, hsplit, List.foldl_append, List.foldl_cons]
  have hb := fold_pre cs i n0 pre none trivial hpre
  have key : ∀ acc, Below n0 acc → bstep cs i acc r0 = some (r0, n0) := by
    intro acc hacc
    unfold bstep
    rw [h0]
    cases acc with
    | none => rfl
    | some p => obtain ⟨r', m⟩ := p; simp only [Below] at hacc; simp [hacc]
  rw [key _ hb]
  exact fold_post cs i r0 n0 post hpost
end PF

namespace PF2
open PF

/-- `w` (non-empty, no space) occupies `[i, i + |w|)` and is followed by a space. -/
structure At (cs : Array Char) (i : Nat) (w : List Char) : Prop where
  chars : ∀ k < w.length, cs[i + k]? = w[k]?
  space : cs[i + w.length]? = some ' '

theorem lit_eq (s : String) (cs : Array Char) (i : Nat) :
    Re.lit s cs i = if (List.range s.toList.length).all (fun k => cs[i + k]? == s.toList[k]?)
      then [i + s.toList.length] else [] := rfl

theorem lit_ne_nil {s : String} {cs : Array Char} {i : Nat} (h : Re.lit s cs i ≠ []) :
    (∀ k < s.toList.length, cs[i + k]? = s.toList[k]?) ∧ Re.lit s cs i = [i + s.toList.length] := by
  rw [lit_eq] at h ⊢
  split at h
  · rename_i hall
    refine ⟨fun k hk => ?_, by simp [hall]⟩
    have := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    simpa using this
  · exact absurd rfl h

/-- A text without spaces that matches at `i` is at most as long as `w`, and equal to `w` if as
long. -/
theorem prefix_bound {cs : Array Char} {i : Nat} {w s : List Char} (hw : At cs i w)
    (hs : ' ' ∉ s) (hm : ∀ k < s.length, cs[i + k]? = s[k]?) :
    s.length ≤ w.length ∧ (s.length = w.length → s = w) := by
  constructor
  · refine Nat.le_of_not_lt fun hlt => ?_
    have := hm w.length (by omega)
    rw [hw.space] at this
    exact hs (List.mem_of_getElem? this.symm)
  · intro heq
    apply List.ext_getElem? 
    intro k
    by_cases hk : k < s.length
    · rw [← hm k hk, hw.chars k (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem fixed_match {cs : Array Char} {i : Nat} {s : String} {t : Token} {m : Nat}
    (h : ruleMatch cs i (.fixed s t) = some m) :
    m = s.toList.length ∧ ∀ k < s.toList.length, cs[i + k]? = s.toList[k]? := by
  simp only [ruleMatch] at h
  by_cases hl : Re.lit s cs i = []
  · rw [hl] at h; simp at h
  · obtain ⟨hk, he⟩ := lit_ne_nil hl
    rw [he] at h
    simp at h
    exact ⟨by omega, hk⟩

theorem lit_nil_of_bound {cs : Array Char} {i : Nat} {w : List Char} {s : String} (hw : At cs i w)
    (hs : ' ' ∉ s.toList) (hlen : w.length < s.toList.length) : Re.lit s cs i = [] := by
  cases h : Re.lit s cs i with
  | nil => rfl
  | cons a l =>
    exfalso
    obtain ⟨hk, _⟩ := lit_ne_nil (s := s) (cs := cs) (i := i) (by simp [h])
    have := (prefix_bound hw hs hk).1
    omega

theorem lit_nil_of_ne {cs : Array Char} {i : Nat} {s : String} {k : Nat} (hk : k < s.toList.length)
    (hne : cs[i + k]? ≠ s.toList[k]?) : Re.lit s cs i = [] := by
  cases h : Re.lit s cs i with
  | nil => rfl
  | cons a l => exact absurd ((lit_ne_nil (s := s) (cs := cs) (i := i) (by simp [h])).1 k hk) hne

/-! ### Pattern combinators -/

theorem seq_nil {a b : Re} {cs : Array Char} {i : Nat} (h : a cs i = []) : Re.seq a b cs i = [] := by
  simp [Re.seq, h]

theorem alt_nil {a b : Re} {cs : Array Char} {i : Nat} (ha : a cs i = []) (hb : b cs i = []) :
    Re.alt a b cs i = [] := by
  simp [Re.alt, ha, hb]

theorem sat_nil {p : Char → Bool} {cs : Array Char} {i : Nat} (h : ∀ c, cs[i]? = some c → p c = false) :
    Re.sat p cs i = [] := by
  unfold Re.sat
  split
  · rename_i hi
    have := h cs[i] (by simp [hi])
    simp [this]
  · rfl

theorem longest_none {r : Re} {cs : Array Char} {i : Nat} (h : r cs i = []) : Re.longest r cs i = none := by
  simp [Re.longest, h]

/-! ### `runLen` -/

theorem runLen_go {p : Char → Bool} {cs : Array Char} : ∀ (k j n : Nat),
    (∀ k' < k, ∃ c, cs[j + k']? = some c ∧ p c = true) →
    (∀ c, cs[j + k]? = some c → p c = false) → runLen.go p cs j n = n + k
  | 0, j, n, _, hstop => by
    unfold runLen.go
    split
    · rename_i hj
      have := hstop cs[j] (by simp [hj])
      simp [this]
    · rfl
  | k + 1, j, n, hrun, hstop => by
    obtain ⟨c, hc, hp⟩ := hrun 0 (by omega)
    simp only [Nat.add_zero] at hc
    have hj : j < cs.size := by
      rcases Nat.lt_or_ge j cs.size with hj | hj
      · exact hj
      · simp [Array.getElem?_eq_none hj] at hc
    unfold runLen.go
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    have : cs[j] = c := by simpa [hj] using hc
    rw [this, ite_eq_left_of_eq_true _ _ (eq_true hp)]
    rw [runLen_go k (j + 1) (n + 1) (fun k' hk' => by
        obtain ⟨c', h1, h2⟩ := hrun (k' + 1) (by omega)
        exact ⟨c', by rw [show j + 1 + k' = j + (k' + 1) by omega]; exact h1, h2⟩)
      (fun c' hc' => hstop c' (by rw [show j + (k + 1) = j + 1 + k by omega]; exact hc'))]
    omega

theorem runLen_eq {p : Char → Bool} {cs : Array Char} {j k : Nat}
    (hrun : ∀ k' < k, ∃ c, cs[j + k']? = some c ∧ p c = true)
    (hstop : ∀ c, cs[j + k]? = some c → p c = false) : runLen p cs j = k := by
  unfold runLen; rw [runLen_go k j 0 hrun hstop]; omega

end PF2

namespace PF3
open PF PF2

/-- First-character facts at a token start. -/
structure Start (cs : Array Char) (i : Nat) (c0 : Char) : Prop where
  get : cs[i]? = some c0
  notWhite : c0 ≠ ' ' ∧ c0 ≠ '\t' ∧ c0 ≠ '\r' ∧ c0 ≠ '\n'
  notQuote2 : c0 ≠ '"'
  notDigit : isDigit c0 = false
  notComment : c0 = '/' → cs[i + 1]? ≠ some '/' ∧ cs[i + 1]? ≠ some '*'
  noBackslash : cs[i + 1]? ≠ some '\\'
  charSafe : c0 = '\'' → cs[i + 2]? ≠ some '\''

theorem white_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .white = none := by
  simp only [ruleMatch]
  rw [runLen_eq (k := 0) (fun _ h => by omega) (fun c hc => by
    rw [Nat.add_zero, h.get] at hc; cases hc
    have := h.notWhite; simp [this.1, this.2.1])]
  simp

theorem newline_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .newline = none := by
  simp only [ruleMatch, h.get]
  have := h.notWhite
  simp [this.2.2.1, this.2.2.2]

theorem lineComment_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .lineComment = none := by
  simp only [ruleMatch, h.get]
  by_cases hc : c0 = '/'
  · have := (h.notComment hc).1; simp [this]
  · simp [hc]

theorem blockComment_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .blockComment = none := by
  simp only [ruleMatch, h.get]
  by_cases hc : c0 = '/'
  · have := (h.notComment hc).2; simp [this]
  · simp [hc]

theorem num_nil {cs i c0} (h : Start cs i c0) : num cs i = [] :=
  seq_nil (sat_nil (fun c hc => by rw [h.get] at hc; cases hc; exact h.notDigit))

theorem lit0x_nil {cs i c0} (h : Start cs i c0) : Re.lit "0x" cs i = [] :=
  lit_nil_of_ne (k := 0) (by decide) (by
    rw [Nat.add_zero, h.get]
    intro he
    have : c0 = '0' := by simpa using he
    have := h.notDigit; subst c0; exact absurd this (by decide))

theorem int_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .int = none := by
  simp only [ruleMatch]
  exact longest_none (alt_nil (num_nil h) (seq_nil (lit0x_nil h)))

theorem float_none {cs i c0} (h : Start cs i c0) (hnan : Re.lit "nan:0x" cs i = []) :
    ruleMatch cs i .float = none := by
  simp only [ruleMatch]
  apply longest_none
  apply alt_nil
  · exact alt_nil (seq_nil (num_nil h)) (seq_nil (num_nil h))
  · exact alt_nil (alt_nil (seq_nil (lit0x_nil h)) (seq_nil (lit0x_nil h))) (seq_nil hnan)

theorem string_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .string = none := by
  simp [ruleMatch, h.get, h.notQuote2]

theorem charPlain_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .charPlain = none := by
  simp only [ruleMatch, h.get]
  by_cases hc : c0 = '\''
  · have := h.charSafe hc
    split <;> simp_all
  · split <;> simp_all

theorem charEscape_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .charEscape = none := by
  simp only [ruleMatch]
  have := h.noBackslash
  split <;> simp_all

theorem charUnicode_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .charUnicode = none := by
  simp only [ruleMatch]
  rw [lit_nil_of_ne (k := 1) (by decide) (by
    intro he; exact h.noBackslash (by simpa [Nat.add_comm] using he))]
  simp

theorem charHex_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .charHex = none := by
  simp only [ruleMatch]
  have := h.noBackslash
  split <;> simp_all

theorem eof_none {cs i c0} (h : Start cs i c0) : ruleMatch cs i .eof = none := by
  have hi : i < cs.size := by
    rcases Nat.lt_or_ge i cs.size with hi | hi
    · exact hi
    · have := h.get; simp [Array.getElem?_eq_none hi] at this
  simp only [ruleMatch]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem complX_le {cs i m} (h : ruleMatch cs i .complX = some m) : m ≤ 1 := by
  simp only [ruleMatch] at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem any_le {cs i m} (h : ruleMatch cs i .any = some m) : m ≤ 1 := by
  simp only [ruleMatch] at h
  split at h <;> simp_all

end PF3

namespace PF4
open PF PF2 PF3

theorem runLen_go_le {p : Char → Bool} {cs : Array Char} : ∀ (k j n : Nat),
    (∃ c, cs[j + k]? = some c ∧ p c = false) → runLen.go p cs j n ≤ n + k
  | 0, j, n, ⟨c, hc, hp⟩ => by
    unfold runLen.go
    have hj : j < cs.size := by
      rcases Nat.lt_or_ge j cs.size with hj | hj
      · exact hj
      · simp [Array.getElem?_eq_none hj] at hc
    have : cs[j] = c := by simpa [hj] using hc
    simp [hj, this, hp]
  | k + 1, j, n, hstop => by
    unfold runLen.go
    split
    · split
      · have := runLen_go_le k (j + 1) (n + 1) (by
          obtain ⟨c, hc, hp⟩ := hstop
          exact ⟨c, by rw [show j + 1 + k = j + (k + 1) by omega]; exact hc, hp⟩)
        omega
      · omega
    · omega

theorem runLen_le {p : Char → Bool} {cs : Array Char} {j k : Nat}
    (h : ∃ c, cs[j + k]? = some c ∧ p c = false) : runLen p cs j ≤ k := by
  unfold runLen; have := runLen_go_le k j 0 h; omega

/-- At a token followed by a space, the identifier rule matches at most the token. -/
theorem ident_le {cs i w m} (hw : At cs i w) (hne : w ≠ []) (h : ruleMatch cs i .ident = some m) :
    m ≤ w.length := by
  have hstop : ∃ c, cs[i + 1 + (w.length - 1)]? = some c ∧ idCont c = false :=
    ⟨' ', by rw [show i + 1 + (w.length - 1) = i + w.length by
      have := List.length_pos_iff.mpr hne; omega]; exact hw.space, by decide⟩
  have hb := runLen_le hstop
  have hl := List.length_pos_iff.mpr hne
  simp only [ruleMatch] at h
  split at h
  · split at h
    · cases h; omega
    · split at h
      · split at h
        · cases h; omega
        · cases h
      · cases h
  · cases h

theorem idCont_of_ascii {c : Char} (h : Identifier.asciiCont c = true) : idCont c = true := by
  simp [idCont, h]

theorem ident_eq {cs i x} (hw : At cs i x) (hx : identText x = true) :
    ruleMatch cs i .ident = some x.length := by
  match x, hx with
  | c :: rest, hx =>
    simp only [identText, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hx
    obtain ⟨hstart, hrest⟩ := hx
    have hc : cs[i]? = some c := by simpa using hw.chars 0 (by simp)
    have hrun : runLen idCont cs (i + 1) = rest.length := by
      apply runLen_eq
      · intro k hk
        refine ⟨rest[k], ?_, idCont_of_ascii (hrest _ (List.getElem_mem hk))⟩
        have := hw.chars (k + 1) (by simp; omega)
        rw [show i + 1 + k = i + (k + 1) by omega, this]; simp
      · intro c' hc'
        have := hw.space
        simp only [List.length_cons] at this
        rw [show i + 1 + rest.length = i + (rest.length + 1) by omega, this] at hc'
        cases hc'; decide
    simp only [ruleMatch, hc]
    rcases hstart with hs | ⟨hu, hne⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [idStart, hs]))]; simp [hrun]; omega
    · have hu' : c = '_' := by simpa using hu
      subst hu'
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
      simp only [beq_self_eq_true, ↓reduceIte]
      have : rest.length > 0 := by
        cases rest with
        | nil => simp at hne
        | cons _ _ => simp
      simp [hrun, this]; omega

end PF4

namespace PF5
open PF PF2 PF3 PF4

theorem start_of_at {cs i c0 rest} (hw : At cs i (c0 :: rest))
    (hwhite : c0 ≠ ' ' ∧ c0 ≠ '\t' ∧ c0 ≠ '\r' ∧ c0 ≠ '\n') (hq : c0 ≠ '"')
    (hd : isDigit c0 = false) (hcom : c0 = '/' → rest.head? ≠ some '/' ∧ rest.head? ≠ some '*')
    (hbs : '\\' ∉ rest) (hchar : c0 = '\'' → cs[i + 2]? ≠ some '\'') : Start cs i c0 := by
  have h1 : cs[i + 1]? = some ((rest.head?).getD ' ') := by
    cases rest with
    | nil => simpa using hw.space
    | cons r _ => simpa using hw.chars 1 (by simp)
  refine ⟨by simpa using hw.chars 0 (by simp), hwhite, hq, hd, fun h => ?_, ?_, hchar⟩
  · rw [h1]; have := hcom h
    cases rest with
    | nil => simp
    | cons r _ => simp_all
  · rw [h1]
    cases rest with
    | nil => simp
    | cons r _ => simp at hbs ⊢; intro e; exact hbs.1 e.symm

theorem nan_nil {cs i w} (hw : At cs i w) (h : w.take 6 ≠ "nan:0x".toList) :
    Re.lit "nan:0x" cs i = [] := by
  cases hl : Re.lit "nan:0x" cs i with
  | nil => rfl
  | cons a l =>
    exfalso
    obtain ⟨hk, _⟩ := lit_ne_nil (s := "nan:0x") (cs := cs) (i := i) (by simp [hl])
    have hb := (prefix_bound hw (by decide) hk).1
    apply h
    apply List.ext_getElem?
    intro k
    by_cases hk6 : k < 6
    · have := hk k (by simpa using hk6)
      rw [List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true hk6), ← hw.chars k (by simp at hb; omega), this]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The fixed rules as a list. -/
def fx : String × Token → Rule := fun (s, t) => .fixed s t

theorem rules_eq : rules = [.white, .newline, .lineComment, .blockComment] ++
    fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
      .charHex, .eof, .complX, .any] := rfl

/-- Decidable facts about the fixed spellings. -/
def spellingOk (s : String) : Bool :=
  match s.toList with
  | c0 :: rest =>
    !s.toList.contains ' ' && c0 != '\t' && c0 != '\r' && c0 != '\n' && c0 != '"' &&
    !isDigit c0 && !(c0 == '/' && (rest.head? == some '/' || rest.head? == some '*')) &&
    !rest.contains '\\' && (c0 != '\'' || rest.isEmpty) && s.toList.take 6 != "nan:0x".toList
  | [] => false


/-- The facts `spellingOk` certifies, in usable form. -/
structure Facts (s : String) (c0 : Char) (rest : List Char) : Prop where
  eq : s.toList = c0 :: rest
  noSpace : ' ' ∉ s.toList
  white : c0 ≠ ' ' ∧ c0 ≠ '\t' ∧ c0 ≠ '\r' ∧ c0 ≠ '\n'
  noQuote : c0 ≠ '"'
  noDigit : isDigit c0 = false
  com : c0 = '/' → rest.head? ≠ some '/' ∧ rest.head? ≠ some '*'
  noBs : '\\' ∉ rest
  qu : c0 = '\'' → rest = []
  nan : s.toList.take 6 ≠ "nan:0x".toList

theorem facts_of_ok {s : String} (h : spellingOk s = true) : ∃ c0 rest, Facts s c0 rest := by
  unfold spellingOk at h
  split at h
  · rename_i c0 rest hl
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    have hsp : ' ' ∉ s.toList := by simpa using h1
    refine ⟨c0, rest, ⟨hl, hsp, ⟨fun e => hsp (by rw [hl, e]; simp), by simpa using h2,
      by simpa using h3, by simpa using h4⟩, by simpa using h5, by simpa using h6, ?_,
      by simpa using h8, ?_, by simpa using h10⟩⟩
    · intro e; subst e; simpa using h7
    · intro e; subst e; simpa using h9
  · simp at h

theorem fixed_ok : (fixedTokens.map (·.1)).all spellingOk = true := by decide

theorem fixed_nodup : (fixedTokens.map (·.1)).Nodup := by decide

end PF5

namespace PF6
open PF PF2 PF3 PF4 PF5

theorem fixed_some {cs i} {w : String} {t : Token} (hw : At cs i w.toList) :
    ruleMatch cs i (.fixed w t) = some w.toList.length := by
  simp only [ruleMatch]
  rw [lit_eq, ite_eq_left_of_eq_true _ _ (eq_true ?_)]
  · simp
  · rw [List.all_eq_true]; intro k hk
    have := hw.chars k (List.mem_range.mp hk)
    simp [this]

theorem fixed_lt {cs i} {w s : String} {t : Token} {m : Nat} (hw : At cs i w.toList)
    (hs : spellingOk s = true) (hne : s ≠ w) (h : ruleMatch cs i (.fixed s t) = some m) :
    m < w.toList.length := by
  obtain ⟨rfl, hk⟩ := fixed_match h
  have hsp : ' ' ∉ s.toList := by
    obtain ⟨_, _, hf⟩ := facts_of_ok hs; exact hf.noSpace
  obtain ⟨hle, heq⟩ := prefix_bound hw hsp hk
  rcases Nat.lt_or_eq_of_le hle with hlt | he
  · exact hlt
  · exact absurd (String.toList_inj.mp (heq he)) hne

theorem fixed_mem_ok {s : String} {t : Token} (h : (s, t) ∈ fixedTokens) : spellingOk s = true :=
  List.all_eq_true.mp fixed_ok s (List.mem_map.mpr ⟨(s, t), h, rfl⟩)

theorem best_word {cs i} {w : String} {t : Token} (hmem : (w, t) ∈ fixedTokens)
    (hw : At cs i w.toList) (hq : w = "'" → cs[i + 2]? ≠ some '\'') :
    best cs i = some (.fixed w t, w.toList.length) := by
  have hok := fixed_mem_ok hmem
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hmem
  have hnd := fixed_nodup
  rw [hpq, List.map_append, List.map_cons] at hnd
  have hnp : w ∉ p.map (·.1) := by
    intro hin
    have := (List.nodup_append.mp hnd).2.2 w hin w (by simp)
    exact this rfl
  have hnq : w ∉ q.map (·.1) := by
    have := (List.nodup_append.mp hnd).2.1
    simp only [List.nodup_cons] at this
    exact this.1
  obtain ⟨c0, rest, hf⟩ := facts_of_ok hok
  have hwl := hf.eq
  rw [hwl] at hw
  have hst : Start cs i c0 := start_of_at hw hf.white hf.noQuote hf.noDigit hf.com hf.noBs
    (fun e => by
      have : w = "'" := by
        apply String.toList_inj.mp; rw [hwl, e, hf.qu e]; rfl
      exact hq this)
  have hnan := hf.nan
  have hlen : w.toList.length = (c0 :: rest).length := by rw [hwl]
  rw [hlen]
  have hw' : At cs i w.toList := by rw [hwl]; exact hw
  have hsplit : rules = ([.white, .newline, .lineComment, .blockComment] ++ p.map fx) ++
      fx (w, t) :: (q.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape,
        .charUnicode, .charHex, .eof, .complX, .any]) := by
    rw [rules_eq, hpq]; simp
  apply best_of_split hsplit
  · have := fixed_some (t := t) hw'; rw [hlen] at this; exact this
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s, t'⟩, hs, rfl⟩)
    · rw [white_none hst] at hm; cases hm
    · rw [newline_none hst] at hm; cases hm
    · rw [lineComment_none hst] at hm; cases hm
    · rw [blockComment_none hst] at hm; cases hm
    · have := fixed_lt hw' (fixed_mem_ok (hpq ▸ List.mem_append_left _ hs))
        (fun e => hnp (List.mem_map.mpr ⟨(s, t'), hs, e⟩)) hm
      rwa [hlen] at this
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with (⟨⟨s, t'⟩, hs, rfl⟩ | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    · have := fixed_lt hw' (fixed_mem_ok (hpq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hs)))
        (fun e => hnq (List.mem_map.mpr ⟨(s, t'), hs, e⟩)) hm
      rw [hlen] at this; omega
    · rw [int_none hst] at hm; cases hm
    · rw [float_none hst (nan_nil hw (by simpa [hwl] using hnan))] at hm; cases hm
    · exact ident_le hw (by simp) hm
    · rw [string_none hst] at hm; cases hm
    · rw [charPlain_none hst] at hm; cases hm
    · rw [charEscape_none hst] at hm; cases hm
    · rw [charUnicode_none hst] at hm; cases hm
    · rw [charHex_none hst] at hm; cases hm
    · rw [eof_none hst] at hm; cases hm
    · have := complX_le hm; simp; omega
    · have := any_le hm; simp; omega

end PF6

namespace PF7
open PF PF2 PF3 PF4 PF5 PF6

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem start_of_ident {cs i c0 rest} (hw : At cs i (c0 :: rest)) (hx : identText (c0 :: rest) = true) :
    Start cs i c0 ∧ (c0 :: rest).take 6 ≠ "nan:0x".toList := by
  simp only [identText, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hx
  obtain ⟨hs, hr⟩ := hx
  have hc0 : Identifier.asciiStart c0 = true ∨ c0 = '_' := by
    rcases hs with h | h
    · exact .inl h
    · exact .inr (by simpa using h.1)
  have notIn : ∀ d : Char, Identifier.asciiStart d = false → d ≠ '_' → c0 ≠ d := by
    intro d hd hu e; subst e; rcases hc0 with h | h <;> simp_all
  refine ⟨start_of_at hw ⟨notIn ' ' rfl (by decide), notIn '\t' rfl (by decide),
      notIn '\r' rfl (by decide), notIn '\n' rfl (by decide)⟩ (notIn '"' rfl (by decide)) ?_
      (fun e => absurd e (notIn '/' rfl (by decide)))
      (fun h => absurd (hr _ h) (by decide))
      (fun e => absurd e (notIn '\'' rfl (by decide))), ?_⟩
  · rcases hc0 with h | h
    · unfold Identifier.asciiStart at h; unfold isDigit
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; intro h3; simp only [char_le_iff] at *
        have : ('0').toNat = 48 := rfl
        have : ('9').toNat = 57 := rfl
        have : ('a').toNat = 97 := rfl
        have : ('z').toNat = 122 := rfl
        have : ('A').toNat = 65 := rfl
        have : ('Z').toNat = 90 := rfl
        omega
    · subst h; decide
  · intro he
    have hmem : ':' ∈ (c0 :: rest).take 6 := by rw [he]; decide
    have hmem' := List.mem_of_mem_take hmem
    simp only [List.mem_cons] at hmem'
    rcases hmem' with e | e
    · exact notIn ':' rfl (by decide) e.symm
    · exact absurd (hr _ e) (by decide)
end PF7

namespace PF8
open PF PF2 PF3 PF4 PF5 PF6 PF7

theorem best_ident {cs i} {x : List Char} (hx : identText x = true)
    (hns : String.ofList x ∉ fixedTokens.map (·.1)) (hw : At cs i x) :
    best cs i = some (.ident, x.length) := by
  match x, hx, hw with
  | c0 :: rest, hx, hw =>
    obtain ⟨hst, hnan⟩ := start_of_ident hw hx
    have hw' : At cs i (String.ofList (c0 :: rest)).toList := by simpa using hw
    have hsplit : rules = ([.white, .newline, .lineComment, .blockComment] ++ fixedTokens.map fx ++
        [.int, .float]) ++ .ident :: [.string, .charPlain, .charEscape, .charUnicode, .charHex,
          .eof, .complX, .any] := by rw [rules_eq]; simp
    apply best_of_split hsplit (ident_eq hw hx)
    · intro r hr m hm
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
      rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s, t'⟩, hs, rfl⟩) | (rfl | rfl)
      · rw [white_none hst] at hm; cases hm
      · rw [newline_none hst] at hm; cases hm
      · rw [lineComment_none hst] at hm; cases hm
      · rw [blockComment_none hst] at hm; cases hm
      · have := fixed_lt hw' (fixed_mem_ok hs)
          (fun e => hns (List.mem_map.mpr ⟨(s, t'), hs, e⟩)) hm
        simpa using this
      · rw [int_none hst] at hm; cases hm
      · rw [float_none hst (nan_nil hw hnan)] at hm; cases hm
    · intro r hr m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [string_none hst] at hm; cases hm
      · rw [charPlain_none hst] at hm; cases hm
      · rw [charEscape_none hst] at hm; cases hm
      · rw [charUnicode_none hst] at hm; cases hm
      · rw [charHex_none hst] at hm; cases hm
      · rw [eof_none hst] at hm; cases hm
      · have := complX_le hm; simp; omega
      · have := any_le hm; simp; omega

/-- At a single space before a token start (or the end), the whitespace rule wins with length 1. -/
theorem best_space {cs i} (h0 : cs[i]? = some ' ')
    (h1 : ∀ c, cs[i + 1]? = some c → c ≠ ' ' ∧ c ≠ '\t') : best cs i = some (.white, 1) := by
  have hsplit : rules = [] ++ .white :: ([.newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex, .eof, .complX, .any]) := by rw [rules_eq]; simp
  have hi : i < cs.size := by
    rcases Nat.lt_or_ge i cs.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at h0
  have hsp : ∀ s ∈ fixedTokens.map (·.1), Re.lit s cs i = [] := by
    intro s hs
    obtain ⟨c0, rest, hf⟩ := facts_of_ok (List.all_eq_true.mp fixed_ok s hs)
    exact lit_nil_of_ne (k := 0) (by rw [hf.eq]; simp)
      (by rw [Nat.add_zero, h0, hf.eq]; simpa using hf.white.1.symm)
  have hnd : ∀ c, cs[i]? = some c → isDigit c = false := by
    intro c hc; rw [h0] at hc; cases hc; decide
  have lit0 : Re.lit "0x" cs i = [] := lit_nil_of_ne (k := 0) (by decide) (by simp [h0])
  have num0 : num cs i = [] := seq_nil (sat_nil hnd)
  apply best_of_split hsplit
  · simp only [ruleMatch]
    rw [runLen_eq (k := 1)]
    · simp
    · intro k hk; refine ⟨' ', ?_, rfl⟩; rw [show k = 0 by omega]; simpa using h0
    · intro c hc; have := h1 c hc; simp [this.1, this.2]
  · simp
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl) | ⟨⟨s, t'⟩, hs, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl)
    · simp [ruleMatch, h0] at hm
    · simp [ruleMatch, h0] at hm
    · simp [ruleMatch, h0] at hm
    · simp only [ruleMatch, fx] at hm
      rw [hsp s (List.mem_map.mpr ⟨(s, t'), hs, rfl⟩)] at hm; simp at hm
    · have hint : int cs i = [] := alt_nil num0 (seq_nil lit0)
      simp only [ruleMatch] at hm
      rw [longest_none hint] at hm; cases hm
    · have hnan : Re.lit "nan:0x" cs i = [] := lit_nil_of_ne (k := 0) (by decide) (by simp [h0])
      have hfl : float cs i = [] := alt_nil (alt_nil (seq_nil num0) (seq_nil num0))
        (alt_nil (alt_nil (seq_nil lit0) (seq_nil lit0)) (seq_nil hnan))
      simp only [ruleMatch] at hm
      rw [longest_none hfl] at hm; cases hm
    · simp [ruleMatch, h0, idStart, Identifier.asciiStart] at hm
    · simp [ruleMatch, h0] at hm
    · simp [ruleMatch, h0] at hm
    · simp only [ruleMatch] at hm; split at hm <;> simp_all
    · simp only [ruleMatch] at hm
      rw [lit_nil_of_ne (k := 0) (by decide) (by simp [h0])] at hm; simp at hm
    · simp only [ruleMatch] at hm; split at hm <;> simp_all
    · simp only [ruleMatch] at hm; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hm; cases hm
    · exact complX_le hm
    · exact any_le hm

/-- At the end of the input, the `eof` rule. -/
theorem best_eof {cs i} (h : i = cs.size) : best cs i = some (.eof, 0) := by
  have hn : cs[i]? = none := by simp [h]
  have hn1 : ∀ k, cs[i + k]? = none := by
    intro k; exact Array.getElem?_eq_none (by omega)
  have hsplit : rules = ([.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex]) ++ .eof :: [.complX, .any] := by rw [rules_eq]; simp
  have hsat : ∀ p : Char → Bool, Re.sat p cs i = [] := fun p => sat_nil (fun c hc => by simp [hn] at hc)
  have hlit : ∀ s : String, s.toList ≠ [] → Re.lit s cs i = [] := by
    intro s hs
    exact lit_nil_of_ne (k := 0) (by cases hl : s.toList <;> simp_all)
      (by rw [hn1 0]; cases hl : s.toList <;> simp_all)
  apply best_of_split hsplit
  · simp [ruleMatch, h]
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s, t'⟩, hs, rfl⟩) | (rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl)
    · simp only [ruleMatch] at hm
      rw [runLen_eq (k := 0) (fun _ h => by omega) (fun c hc => by simp [hn] at hc)] at hm
      simp at hm
    · simp [ruleMatch, hn] at hm
    · simp [ruleMatch, hn] at hm
    · simp [ruleMatch, hn] at hm
    · simp only [ruleMatch, fx] at hm
      obtain ⟨c0, rest, hf⟩ := facts_of_ok (fixed_mem_ok hs)
      rw [hlit s (by rw [hf.eq]; simp)] at hm; simp at hm
    · have num0 : num cs i = [] := seq_nil (hsat _)
      have hint : int cs i = [] := alt_nil num0 (seq_nil (hlit "0x" (by decide)))
      simp only [ruleMatch] at hm
      rw [longest_none hint] at hm; cases hm
    · have num0 : num cs i = [] := seq_nil (hsat _)
      have hfl : float cs i = [] := alt_nil (alt_nil (seq_nil num0) (seq_nil num0))
        (alt_nil (alt_nil (seq_nil (hlit "0x" (by decide))) (seq_nil (hlit "0x" (by decide))))
          (seq_nil (hlit "nan:0x" (by decide))))
      simp only [ruleMatch] at hm
      rw [longest_none hfl] at hm; cases hm
    · simp [ruleMatch, hn] at hm
    · simp [ruleMatch, hn] at hm
    · simp [ruleMatch, hn] at hm
    · simp only [ruleMatch] at hm; split at hm <;> simp_all
    · simp only [ruleMatch] at hm
      rw [hlit "'\\u{" (by decide)] at hm; simp at hm
    · simp only [ruleMatch] at hm; split at hm <;> simp_all
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only [ruleMatch, hn] at hm; cases hm
    · simp only [ruleMatch] at hm; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at hm; cases hm
end PF8

namespace PT
open PF PF2 PF3 PF4 PF5 PF6 PF7 PF8

theorem fixed_not_eof : fixedTokens.all (fun p => p.2 != .eof) = true := by decide

theorem lookup_mem {w : String} (h : spellings.contains w = true) :
    ∃ t, fixedTokens.lookup w = some t ∧ (w, t) ∈ fixedTokens ∧ t ≠ .eof := by
  have hm : w ∈ fixedTokens.map (·.1) := by simpa [spellings] using h
  obtain ⟨⟨w', t⟩, hmem, rfl⟩ := List.mem_map.mp hm
  cases hl : fixedTokens.lookup w' with
  | none =>
    have := List.lookup_eq_none_iff.mp hl (w', t) hmem
    simp at this
  | some t' =>
    have hmem' : (w', t') ∈ fixedTokens := by
      obtain ⟨l₁, l₂, he, _⟩ := List.lookup_eq_some_iff.mp hl
      rw [he]; simp
    refine ⟨t', rfl, hmem', ?_⟩
    have := List.all_eq_true.mp fixed_not_eof _ hmem'
    simpa using this

/-- The first character of a valid token: not a space or tab, and a quote only for `'`. -/
theorem first_char {t : PTok} (hv : t.valid = true) :
    ∃ c0 rest, t.text.toList = c0 :: rest ∧ c0 ≠ ' ' ∧ c0 ≠ '\t' ∧
      (c0 = '\'' → t = .word "'") := by
  cases t with
  | word w =>
    obtain ⟨_, _, hmem, _⟩ := lookup_mem hv
    obtain ⟨c0, rest, hf⟩ := facts_of_ok (fixed_mem_ok hmem)
    refine ⟨c0, rest, hf.eq, hf.white.1, hf.white.2.1, fun e => ?_⟩
    have := hf.qu e
    simp only [PTok.word.injEq]
    apply String.toList_inj.mp; rw [hf.eq, e, this]; rfl
  | ident x =>
    simp only [PTok.valid, Bool.and_eq_true] at hv
    obtain ⟨hx, _⟩ := hv
    match hxl : x.toList, hx with
    | c0 :: rest, hx =>
      simp only [identText, Bool.and_eq_true, Bool.or_eq_true] at hx
      have hc : Identifier.asciiStart c0 = true ∨ c0 = '_' := by
        rcases hx.1 with h | h
        · exact .inl h
        · exact .inr (by simpa using h.1)
      refine ⟨c0, rest, rfl, ?_, ?_, ?_⟩ <;>
        intro e <;> (rcases hc with h | h) <;> subst e <;> simp_all <;> contradiction
end PT

namespace PR
open PF PF2 PF3 PF4 PF5 PF6 PF7 PF8 PT

theorem getElem?_arr {cs : Array Char} {k : Nat} : cs[k]? = cs.toList[k]? := by simp

theorem at_of_list {cs : Array Char} {pre w post : List Char} (h : cs.toList = pre ++ w ++ ' ' :: post) :
    At cs pre.length w := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk]
  · rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega)]
    simp

theorem extract_of_list {cs : Array Char} {pre w post : List Char} (h : cs.toList = pre ++ w ++ post) :
    (cs.extract pre.length (pre.length + w.length)).toList = w := by
  rw [Array.toList_extract, h]
  simp [List.extract]

theorem invalid_ascii_go : ∀ (l : List Char) (k : Nat) (first : Bool), (∀ c ∈ l, c.toNat < 128) →
    invalidIdentChar.go l k first = none
  | [], _, _, _ => rfl
  | c :: l, k, first, h => by
    unfold invalidIdentChar.go
    have hc : c.toNat < 0x80 := h c (by simp)
    simp only [hc, decide_true, Bool.true_or, ↓reduceIte]
    exact invalid_ascii_go l (k + 1) false (fun c' hc' => h c' (by simp [hc']))

theorem ascii_of_identText {x : List Char} (hx : identText x = true) : ∀ c ∈ x, c.toNat < 128 := by
  match x, hx with
  | c0 :: rest, hx =>
    simp only [identText, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hx
    have hstart : c0.toNat < 128 := by
      rcases hx.1 with h | h
      · unfold Identifier.asciiStart at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        have : ('z').toNat = 122 := rfl
        have : ('Z').toNat = 90 := rfl
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [char_le_iff] at h2; omega)
      · have : c0 = '_' := by simpa using h.1
        subst this; decide
    have hcont : ∀ c, Identifier.asciiCont c = true → c.toNat < 128 := by
      intro c h
      rcases Nat.lt_or_ge c.toNat 128 with h' | h'
      · exact h'
      · exfalso
        unfold Identifier.asciiCont Identifier.asciiStart at h
        have : ('z').toNat = 122 := rfl
        have : ('Z').toNat = 90 := rfl
        have : ('9').toNat = 57 := rfl
        have hu : c ≠ '_' := fun e => by subst e; revert h'; decide
        have hq : c ≠ '\'' := fun e => by subst e; revert h'; decide
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hu, hq,
          or_false, char_le_iff] at h
        omega
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hstart
    · exact hcont c (hx.2 c hc)

end PR

namespace PS
open PF PF2 PF3 PF4 PF5 PF6 PF7 PF8 PT PR

theorem step_word {src : LexSource} {pre post : List Char} {w : String} {t : Token}
    (hmem : (w, t) ∈ fixedTokens) (h : src.chars.toList = pre ++ w.toList ++ ' ' :: post)
    (hq : w = "'" → post.head? ≠ some '\'') :
    ∃ l, Lex.step src pre.length = .ok (some ⟨t, l⟩, pre.length + w.toList.length) := by
  have hw := at_of_list h
  have hb := best_word hmem hw (fun e => by
    have := hq e
    subst e
    rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega)]
    cases post with
    | nil => simp
    | cons p ps => simp at this ⊢; exact fun e' => this e')
  exact ⟨_, by simp only [Lex.step, hb]; rfl⟩

theorem step_ident {src : LexSource} {pre post : List Char} {x : List Char}
    (hx : identText x = true) (hns : String.ofList x ∉ fixedTokens.map (·.1))
    (h : src.chars.toList = pre ++ x ++ ' ' :: post) :
    ∃ l, Lex.step src pre.length = .ok (some ⟨.ident (String.ofList x), l⟩, pre.length + x.length) := by
  have hw := at_of_list h
  have hb := best_ident hx hns hw
  have hext := extract_of_list (post := ' ' :: post) (by rw [h])
  have hinv : invalidIdentChar x = none := invalid_ascii_go x 0 true (ascii_of_identText hx)
  refine ⟨src.loc pre.length (pre.length + x.length), ?_⟩
  simp only [Lex.step, hb, hext, hinv]

theorem step_space {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ ' ' :: post) (hp : ∀ c, post.head? = some c → c ≠ ' ' ∧ c ≠ '\t') :
    Lex.step src pre.length = .ok (none, pre.length + 1) := by
  have hb : best src.chars pre.length = some (.white, 1) := best_space
    (by rw [getElem?_arr, h]; simp)
    (fun c hc => hp c (by
      rw [getElem?_arr, h, List.getElem?_append_right (by omega)] at hc
      cases post with
      | nil => simp at hc
      | cons p ps => simpa using hc))
  simp only [Lex.step, hb]

theorem step_eof {src : LexSource} {i : Nat} (h : i = src.chars.size) :
    ∃ l, Lex.step src i = .ok (some ⟨.eof, l⟩, i) := by
  exact ⟨_, by simp only [Lex.step, best_eof h]; rfl⟩

end PS

namespace PRun
open PF PF2 PF3 PF4 PF5 PF6 PF7 PF8 PT PR PS

theorem spellChars_cons (t : PTok) (ts : List PTok) :
    spellChars (t :: ts) = t.text.toList ++ ' ' :: spellChars ts := by
  simp [spellChars]

theorem head_ok {ts : List PTok} (hv : ts.all PTok.valid = true) :
    ∀ c, (spellChars ts).head? = some c → c ≠ ' ' ∧ c ≠ '\t' ∧ (c = '\'' → ts.head? = some (.word "'")) := by
  intro c hc
  cases ts with
  | nil => simp [spellChars] at hc
  | cons u us =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨c0, rest, he, h1, h2, h3⟩ := first_char hv.1
    rw [spellChars_cons, he] at hc
    simp at hc; subst hc
    exact ⟨h1, h2, fun e => by simp [h3 e]⟩

theorem run_spell (src : LexSource) : ∀ (ts : List PTok) (pre : List Char) (fuel : Nat)
    (acc : Array LToken), InProfile ts = true → src.chars.toList = pre ++ spellChars ts →
    2 * ts.length + 1 ≤ fuel →
    ∃ out, Lex.run src fuel pre.length acc = .ok out ∧
      out.toList.map (·.tok) = acc.toList.map (·.tok) ++ ts.map PTok.full ++ [.eof]
  | [], pre, fuel, acc, _, h, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hsize : pre.length = src.chars.size := by
      rw [← Array.length_toList, h]; simp [spellChars]
    obtain ⟨l, hs⟩ := step_eof hsize
    refine ⟨acc.push ⟨.eof, l⟩, ?_, by simp⟩
    simp [Lex.run, hs, bind, Except.bind]
  | t :: ts, pre, fuel, acc, hp, h, hf => by
    simp only [InProfile, Bool.and_eq_true, List.all_cons] at hp
    obtain ⟨⟨hvt, hvs⟩, hq⟩ := hp
    have hqs : quoteSafe ts = true := by
      cases ts with
      | nil => rfl
      | cons u us => simp only [quoteSafe, Bool.and_eq_true] at hq; exact hq.2
    have hprof : InProfile ts = true := by simp [InProfile, hvs, hqs]
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hf; omega⟩
    rw [spellChars_cons] at h
    have hhead := head_ok hvs
    -- the token step
    obtain ⟨tk, hstep, htok, hne⟩ : ∃ lt, Lex.step src pre.length =
        .ok (some lt, pre.length + t.text.toList.length) ∧ lt.tok = t.full ∧ lt.tok ≠ .eof := by
      cases t with
      | word w =>
        obtain ⟨t', hl, hmem, hne⟩ := lookup_mem hvt
        obtain ⟨l, hs⟩ := step_word (pre := pre) (post := spellChars ts) hmem
          (by rw [h]; simp [PTok.text]) (fun e hc => by
          subst e
          obtain ⟨_, _, h3⟩ := hhead '\'' hc
          have := h3 rfl
          cases ts with
          | nil => simp at this
          | cons u us =>
            simp at this; subst this
            simp [quoteSafe] at hq)
        exact ⟨⟨t', l⟩, hs, by simp [PTok.full, hl], hne⟩
      | ident x =>
        simp only [PTok.valid, Bool.and_eq_true, Bool.not_eq_true'] at hvt
        have hns : String.ofList x.toList ∉ fixedTokens.map (·.1) := by
          simpa [spellings] using hvt.2
        obtain ⟨l, hs⟩ := step_ident (pre := pre) (post := spellChars ts) hvt.1 hns
          (by rw [h]; simp [PTok.text])
        exact ⟨⟨.ident (String.ofList x.toList), l⟩, by simpa [PTok.text] using hs,
          by simp [PTok.full], by simp⟩
    -- the space step
    have hspace : Lex.step src (pre ++ t.text.toList).length =
        .ok (none, (pre ++ t.text.toList).length + 1) :=
      step_space (post := spellChars ts) (by rw [h]; simp)
        (fun c hc => by have := hhead c hc; exact ⟨this.1, this.2.1⟩)
    obtain ⟨out, hrun, hout⟩ := run_spell src ts (pre ++ t.text.toList ++ [' ']) f
      (acc.push tk) hprof (by rw [h]; simp) (by simp at hf ⊢; omega)
    refine ⟨out, ?_, ?_⟩
    · have hne' : (tk.tok == .eof) = false := by simpa using hne
      simp only [Lex.run, hstep, bind, Except.bind, hne', Bool.false_eq_true, ↓reduceIte]
      rw [show pre.length + t.text.toList.length = (pre ++ t.text.toList).length by simp]
      simp only [hspace]
      rw [show (pre ++ t.text.toList).length + 1 = (pre ++ t.text.toList ++ [' ']).length by
        simp; omega]
      exact hrun
    · rw [hout]; simp [htok]
end PRun

namespace FG
open PF2 PF5 PF7 PT
open Silmaril.Wasm.Wax (keywords symbols)

/-- A spaceless text that is a prefix of `w ++ ' ' :: rest` is at most as long as `w`, and is
`w` if as long. -/
theorem list_prefix_bound {v w rest : List Char} (hs : ' ' ∉ v) (hp : v <+: w ++ ' ' :: rest) :
    v.length ≤ w.length ∧ (v.length = w.length → v = w) := by
  obtain ⟨u, hu⟩ := hp
  have hk : ∀ k < v.length, (w ++ ' ' :: rest)[k]? = v[k]? := by
    intro k hk; rw [← hu, List.getElem?_append_left hk]
  constructor
  · refine Nat.le_of_not_lt fun hlt => ?_
    have := hk w.length hlt
    rw [List.getElem?_append_right (by omega)] at this
    simp at this
    exact hs (List.mem_of_getElem? this.symm)
  · intro heq
    apply List.ext_getElem?
    intro k
    by_cases hk' : k < v.length
    · rw [← hk k hk', List.getElem?_append_left (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The fold of `longestWord`. -/
def lw (cs : List Char) (best : Option String) (w : String) : Option String :=
  if w.toList.isPrefixOf cs then
    match best with
    | some b => if w.length > b.length then some w else best
    | none => some w
  else best

theorem longestWord_eq (ws : List String) (cs : List Char) :
    Silmaril.Wasm.Wax.Lex.longestWord ws cs = ws.foldl (lw cs) none := rfl

/-- The result of the fold is the initial value or a prefix word of the list. -/
theorem lw_result (cs : List Char) : ∀ (ws : List String) (acc : Option String) (b : String),
    ws.foldl (lw cs) acc = some b → acc = some b ∨ (b ∈ ws ∧ b.toList <+: cs)
  | [], acc, b, h => .inl h
  | v :: vs, acc, b, h => by
    simp only [List.foldl_cons] at h
    rcases lw_result cs vs _ b h with h' | h'
    · unfold lw at h'
      split at h'
      · rename_i hpre
        split at h'
        · split at h'
          · cases h'; exact .inr ⟨by simp, List.isPrefixOf_iff_prefix.mp hpre⟩
          · exact .inl h'
        · cases h'; exact .inr ⟨by simp, List.isPrefixOf_iff_prefix.mp hpre⟩
      · exact .inl h'
    · exact .inr ⟨by simp [h'.1], h'.2⟩

/-- The fold reaches at least the length of every prefix word in the list. -/
theorem lw_max (cs : List Char) : ∀ (ws : List String) (acc : Option String),
    (∀ a, acc = some a → ∃ b, ws.foldl (lw cs) acc = some b ∧ a.length ≤ b.length) ∧
    (∀ v ∈ ws, v.toList <+: cs → ∃ b, ws.foldl (lw cs) acc = some b ∧ v.length ≤ b.length)
  | [], acc => ⟨fun a h => ⟨a, h, Nat.le_refl _⟩, fun _ h => by simp at h⟩
  | v :: vs, acc => by
    have ih := lw_max cs vs (lw cs acc v)
    have step : ∀ a, acc = some a → ∃ a', lw cs acc v = some a' ∧ a.length ≤ a'.length := by
      intro a ha; subst ha; simp only [lw]
      split
      · split
        · rename_i hgt; exact ⟨v, rfl, Nat.le_of_lt hgt⟩
        · exact ⟨a, rfl, Nat.le_refl _⟩
      · exact ⟨a, rfl, Nat.le_refl _⟩
    have stepv : v.toList <+: cs → ∃ a', lw cs acc v = some a' ∧ v.length ≤ a'.length := by
      intro hp; unfold lw
      rw [ite_eq_left_of_eq_true _ _ (eq_true (List.isPrefixOf_iff_prefix.mpr hp))]
      cases acc with
      | none => exact ⟨v, rfl, Nat.le_refl _⟩
      | some b =>
        simp only
        split
        · exact ⟨v, rfl, Nat.le_refl _⟩
        · exact ⟨b, rfl, by omega⟩
    refine ⟨fun a ha => ?_, fun u hu hp => ?_⟩
    · obtain ⟨a', h1, h2⟩ := step a ha
      obtain ⟨b, hb, hb2⟩ := ih.1 a' h1
      exact ⟨b, by simpa using hb, by omega⟩
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · obtain ⟨a', h1, h2⟩ := stepv hp
        obtain ⟨b, hb, hb2⟩ := ih.1 a' h1
        exact ⟨b, by simpa using hb, by omega⟩
      · obtain ⟨b, hb, hb2⟩ := ih.2 u hu hp
        exact ⟨b, by simpa using hb, hb2⟩

end FG

namespace FS
open PF2 PF5 PF7 PT FG
open Silmaril.Wasm.Wax (keywords symbols)

theorem numLen_zero {c0 : Char} {rest : List Char} (h : Silmaril.Wasm.Wax.Lex.isDigit c0 = false) :
    Silmaril.Wasm.Wax.Lex.numLen (c0 :: rest) = 0 := by
  simp [Silmaril.Wasm.Wax.Lex.numLen, Silmaril.Wasm.Wax.Lex.digitsLen, h]

theorem intLen_zero {c0 : Char} {rest : List Char} (h : Silmaril.Wasm.Wax.Lex.isDigit c0 = false) :
    Silmaril.Wasm.Wax.Lex.intLen (c0 :: rest) = 0 := by
  unfold Silmaril.Wasm.Wax.Lex.intLen
  rw [numLen_zero h]
  split
  · rename_i r he; cases he; exact absurd h (by decide)
  · rfl

theorem floatLen_zero {c0 : Char} {rest : List Char} (h : Silmaril.Wasm.Wax.Lex.isDigit c0 = false)
    (hnan : ¬ ("nan:0x".toList <+: c0 :: rest)) :
    Silmaril.Wasm.Wax.Lex.floatLen (c0 :: rest) = 0 := by
  unfold Silmaril.Wasm.Wax.Lex.floatLen
  have hdec : Silmaril.Wasm.Wax.Lex.floatShape Silmaril.Wasm.Wax.Lex.numLen
      (fun c => c == 'e' || c == 'E') (c0 :: rest) = 0 := by
    unfold Silmaril.Wasm.Wax.Lex.floatShape; rw [numLen_zero h]; simp
  rw [hdec]
  split
  · rename_i r he; cases he; exact absurd h (by decide)
  · split
    · rename_i r he
      exact absurd (by rw [he]; exact ⟨r, rfl⟩) hnan
    · simp

end FS

namespace FT
open PF2 PF4 PF5 PF7 PT FG FS
open Silmaril.Wasm.Wax (keywords symbols)

theorem takeWhile_le {p : Char → Bool} (hp : p ' ' = false) : ∀ (a r : List Char),
    ((a ++ ' ' :: r).takeWhile p).length ≤ a.length
  | [], r => by simp [hp]
  | c :: a, r => by
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · simp; exact takeWhile_le hp a r
    · simp

theorem takeWhile_eq {p : Char → Bool} (hp : p ' ' = false) : ∀ (a r : List Char),
    (∀ c ∈ a, p c = true) → (a ++ ' ' :: r).takeWhile p = a
  | [], r, _ => by simp [hp]
  | c :: a, r, h => by
    simp only [List.cons_append, List.takeWhile_cons, h c (by simp), ↓reduceIte]
    rw [takeWhile_eq hp a r (fun c' hc' => h c' (by simp [hc']))]

theorem identLen_le {c0 : Char} {w r : List Char} :
    Silmaril.Wasm.Wax.Lex.identLen (c0 :: (w ++ ' ' :: r)) ≤ w.length + 1 := by
  have := takeWhile_le (p := Silmaril.Wasm.Wax.Lex.isIdCont) (by decide) w r
  simp only [Silmaril.Wasm.Wax.Lex.identLen]
  split
  · omega
  · split
    · split <;> omega
    · omega

theorem identLen_eq {x r : List Char} (hx : identText x = true) :
    Silmaril.Wasm.Wax.Lex.identLen (x ++ ' ' :: r) = x.length := by
  match x, hx with
  | c0 :: rest, hx =>
    simp only [identText, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hx
    have hcont : ∀ c ∈ rest, Silmaril.Wasm.Wax.Lex.isIdCont c = true := fun c hc => hx.2 c hc
    have ht := takeWhile_eq (p := Silmaril.Wasm.Wax.Lex.isIdCont) (by decide) rest r hcont
    simp only [List.cons_append, Silmaril.Wasm.Wax.Lex.identLen]
    rcases hx.1 with h | ⟨hu, hne⟩
    · have : Silmaril.Wasm.Wax.Lex.isLetter c0 = true := h
      simp [this, ht]; omega
    · have hu' : c0 = '_' := by simpa using hu
      subst hu'
      have hl : rest.length > 0 := by cases rest <;> simp_all
      simp [ht, hl, Silmaril.Wasm.Wax.Lex.isLetter]; omega

end FT

namespace FU
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT
open Silmaril.Wasm.Wax (keywords symbols)

theorem words_sub : (keywords ++ symbols).all (fun w => spellings.contains w) = true := by decide
theorem words_sup : spellings.all (fun w => (keywords ++ symbols).contains w) = true := by decide

theorem word_ok {b : String} (hb : b ∈ keywords ++ symbols) : spellingOk b = true := by
  have := List.all_eq_true.mp words_sub b hb
  exact List.all_eq_true.mp fixed_ok b (by simpa [spellings] using this)

theorem mem_words {w : String} (h : spellings.contains w = true) : w ∈ keywords ++ symbols := by
  have := List.all_eq_true.mp words_sup w (by simpa using h)
  simpa using this

theorem longest_word {w : String} {rest : List Char} (hw : spellings.contains w = true) :
    Silmaril.Wasm.Wax.Lex.longestWord (keywords ++ symbols) (w.toList ++ ' ' :: rest) = some w := by
  rw [longestWord_eq]
  obtain ⟨b, hb, hlen⟩ := (lw_max (w.toList ++ ' ' :: rest) (keywords ++ symbols) none).2 w
    (mem_words hw) ⟨' ' :: rest, rfl⟩
  rcases lw_result _ _ none b hb with h | ⟨hbm, hbp⟩
  · cases h
  · obtain ⟨_, _, hf⟩ := facts_of_ok (word_ok hbm)
    obtain ⟨hle, heq⟩ := list_prefix_bound hf.noSpace hbp
    have hle' := hle
    simp only [String.length_toList] at hle'
    have : b = w := String.toList_inj.mp (heq (by rw [String.length_toList, String.length_toList]; omega))
    rw [hb, this]

theorem longest_ident {x : List Char} {rest : List Char} (hns : String.ofList x ∉ fixedTokens.map (·.1))
    (hx : identText x = true) :
    ((Silmaril.Wasm.Wax.Lex.longestWord (keywords ++ symbols) (x ++ ' ' :: rest)).map String.length).getD 0
      < x.length := by
  rw [longestWord_eq]
  have hpos : 0 < x.length := by cases x <;> simp_all [identText]
  cases hb : (keywords ++ symbols).foldl (lw (x ++ ' ' :: rest)) none with
  | none => simpa using hpos
  | some b =>
    rcases lw_result _ _ none b hb with h | ⟨hbm, hbp⟩
    · cases h
    · obtain ⟨_, _, hf⟩ := facts_of_ok (word_ok hbm)
      obtain ⟨hle, heq⟩ := list_prefix_bound hf.noSpace hbp
      simp only [Option.map_some, Option.getD_some]
      rcases Nat.lt_or_eq_of_le hle with hlt | he
      · rw [String.length_toList] at hlt; exact hlt
      · exfalso
        have := heq he
        apply hns
        have hbs : b ∈ spellings := by
          have := List.all_eq_true.mp words_sub b hbm; simpa using this
        rw [← this]; simpa [spellings] using hbs

end FU

namespace FV

theorem isDigit_same (c : Char) : Silmaril.Wasm.Wax.Lex.isDigit c = Silmaril.Wasm.Wax.Full.Lex.isDigit c := rfl
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT FU
open Silmaril.Wasm.Wax (keywords symbols)

theorem charLit_quote {rest : List Char} (h : rest.head? ≠ some '\'') :
    Silmaril.Wasm.Wax.Lex.charLit ('\'' :: ' ' :: rest) = .ok none := by
  cases rest with
  | nil => rfl
  | cons c r =>
    have : c ≠ '\'' := fun e => h (by simp [e])
    simp [Silmaril.Wasm.Wax.Lex.charLit, this]

theorem frag_step_word {w : String} {rest : List Char} (hw : spellings.contains w = true)
    (hq : w = "'" → rest.head? ≠ some '\'') :
    Silmaril.Wasm.Wax.Lex.step (w.toList ++ ' ' :: rest) = .ok (some (fragWord w), w.length) := by
  obtain ⟨c0, rw', hf⟩ := facts_of_ok (word_ok (mem_words hw))
  have hlw := longest_word (rest := rest) hw
  have hnan : ¬ ("nan:0x".toList <+: w.toList ++ ' ' :: rest) := by
    intro hp
    obtain ⟨hle, _⟩ := list_prefix_bound (by decide) hp
    apply hf.nan
    have hp2 : "nan:0x".toList <+: w.toList :=
      List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hle
    rw [List.prefix_iff_eq_take] at hp2
    rw [show ("nan:0x".toList.length) = 6 from rfl] at hp2
    exact hp2.symm
  have heq := hf.eq
  rw [heq] at hlw hnan
  have hint := intLen_zero (rest := rw' ++ ' ' :: rest) (by rw [isDigit_same]; exact hf.noDigit)
  have hfl := floatLen_zero (rest := rw' ++ ' ' :: rest) (by rw [isDigit_same]; exact hf.noDigit) (by simpa using hnan)
  have hid := identLen_le (c0 := c0) (w := rw') (r := rest)
  have hwlen : w.length = rw'.length + 1 := by rw [← String.length_toList, heq]; simp
  obtain ⟨hw1, hw2, hw3, hw4⟩ := hf.white
  simp only [List.cons_append] at hlw
  have hmax : max ((Option.map String.length (some w)).getD 0)
      (max 0 (max 0 (Silmaril.Wasm.Wax.Lex.identLen (c0 :: (rw' ++ ' ' :: rest))))) = w.length := by
    simp only [Option.map_some, Option.getD_some]; omega
  have hmax2 : max w.length (Silmaril.Wasm.Wax.Lex.identLen (c0 :: (rw' ++ ' ' :: rest))) = w.length :=
    Nat.max_eq_left (by omega)
  have hb1 : (c0 == ' ' || c0 == '\t' || c0 == '\n') = false := by
    simp [hw1, hw2, hw4]
  have hb2 : (c0 == '\r') = false := by simp [hw3]
  have hb3 : (c0 == '"') = false := by simp [hf.noQuote]
  have hpos : w.length ≠ 0 := by omega
  rw [heq]
  simp only [List.cons_append]
  unfold Silmaril.Wasm.Wax.Lex.step
  by_cases hs : c0 = '/'
  · have hc := hf.com hs
    have hm : ∃ d ds, rw' ++ ' ' :: rest = d :: ds ∧ d ≠ '/' ∧ d ≠ '*' := by
      cases rw' with
      | nil => exact ⟨' ', rest, rfl, by decide, by decide⟩
      | cons d ds => exact ⟨d, ds ++ ' ' :: rest, rfl, by simpa using hc.1, by simpa using hc.2⟩
    obtain ⟨d, ds, hds, hd1, hd2⟩ := hm
    subst hs
    rw [hds] at hlw hint hfl hmax2 ⊢
    simp only [show ('/' == ' ' || '/' == '\t' || '/' == '\n') = false from rfl,
      show ('/' == '\r') = false from rfl, show ('/' == '"') = false from rfl,
      show ('/' == '\'') = false from rfl, show ('/' == '/') = true from rfl,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i e; cases e; exact absurd rfl hd1
    · rename_i e; cases e; exact absurd rfl hd2
    · simp [hlw, hint, hfl, hmax2, hpos,  pure, Except.pure, fragWord]
  · have hs' : (c0 == '/') = false := by simp [hs]
    by_cases hqu : c0 = '\''
    · have hrw : rw' = [] := hf.qu hqu
      subst hqu; subst hrw
      simp only [List.nil_append] at hmax2
      have hwq : w = "'" := String.toList_inj.mp (by rw [heq]; rfl)
      have hcl := charLit_quote (hq hwq)
      simp only [hb1, hb2, hb3, hs', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.nil_append] at *
      simp [hcl, hlw, hint, hfl,  hmax2, hpos, bind, Except.bind, pure, Except.pure, fragWord]
    · have hq' : (c0 == '\'') = false := by simp [hqu]
      simp only [hb1, hb2, hb3, hs', hq', Bool.false_eq_true, ↓reduceIte]
      simp [hlw, hint, hfl,  hmax2, hpos,  pure, Except.pure, fragWord]

end FV

namespace FW
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT FU FV PR
open Silmaril.Wasm.Wax (keywords symbols)

theorem ident_head_ne {c0 : Char} {rw' : List Char} (hx : identText (c0 :: rw') = true) (d : Char)
    (hd : Identifier.asciiStart d = false) (hu : d ≠ '_') : c0 ≠ d := by
  intro e; subst e
  simp only [identText, Bool.and_eq_true,  hd, Bool.false_or] at hx
  exact hu (by simpa using hx.1.1)

theorem frag_step_ident {x rest : List Char} (hx : identText x = true)
    (hns : String.ofList x ∉ fixedTokens.map (·.1)) :
    Silmaril.Wasm.Wax.Lex.step (x ++ ' ' :: rest) =
      .ok (some (.ident (String.ofList x)), x.length) := by
  have hlw := longest_ident (rest := rest) hns hx
  have hid := identLen_eq (r := rest) hx
  match x, hx, hlw, hid with
  | c0 :: rw', hx, hlw, hid =>
    have hat : At (c0 :: rw' ++ ' ' :: rest).toArray ([] : List Char).length (c0 :: rw') :=
      at_of_list (post := rest) (by simp)
    obtain ⟨⟨_, _, _, hd, _, _, _⟩, hnan6⟩ := start_of_ident hat hx
    have hnan : ¬ ("nan:0x".toList <+: c0 :: (rw' ++ ' ' :: rest)) := by
      intro hp
      have hp' : "nan:0x".toList <+: (c0 :: rw') ++ ' ' :: rest := by
        rw [List.cons_append]; exact hp
      obtain ⟨hle, _⟩ := list_prefix_bound (v := "nan:0x".toList) (by decide) hp'
      apply hnan6
      have hp2 : "nan:0x".toList <+: c0 :: rw' :=
        List.prefix_of_prefix_length_le hp' (List.prefix_append _ _) hle
      rw [List.prefix_iff_eq_take] at hp2
      exact hp2.symm
    have hint := intLen_zero (rest := rw' ++ ' ' :: rest) (by rw [isDigit_same]; exact hd)
    have hfl := floatLen_zero (rest := rw' ++ ' ' :: rest) (by rw [isDigit_same]; exact hd) hnan
    simp only [List.cons_append] at hlw hid
    have hlen : (c0 :: rw').length ≠ 0 := by simp
    have hb1 : (c0 == ' ' || c0 == '\t' || c0 == '\n') = false := by
      simp [ident_head_ne hx ' ' rfl (by decide), ident_head_ne hx '\t' rfl (by decide),
        ident_head_ne hx '\n' rfl (by decide)]
    have hb2 : (c0 == '\r') = false := by simp [ident_head_ne hx '\r' rfl (by decide)]
    have hb3 : (c0 == '"') = false := by simp [ident_head_ne hx '"' rfl (by decide)]
    have hs' : (c0 == '/') = false := by simp [ident_head_ne hx '/' rfl (by decide)]
    have hq' : (c0 == '\'') = false := by simp [ident_head_ne hx '\'' rfl (by decide)]
    have hmax : max ((Option.map String.length (Silmaril.Wasm.Wax.Lex.longestWord (keywords ++ symbols)
        (c0 :: (rw' ++ ' ' :: rest)))).getD 0) (max 0 (max 0 (c0 :: rw').length)) =
        (c0 :: rw').length := by omega
    have hne : ((Option.map String.length (Silmaril.Wasm.Wax.Lex.longestWord (keywords ++ symbols)
        (c0 :: (rw' ++ ' ' :: rest)))).getD 0) ≠ (c0 :: rw').length := Nat.ne_of_lt hlw
    have htake : (c0 :: (rw' ++ ' ' :: rest)).take (c0 :: rw').length = c0 :: rw' := by simp
    simp only [List.cons_append]
    unfold Silmaril.Wasm.Wax.Lex.step
    simp only [hb1, hb2, hb3, hs', hq', Bool.false_eq_true, ↓reduceIte, hint, hfl, hid, hmax, hne,
      hlen, htake]
    simp [pure, Except.pure]

theorem frag_step_space (rest : List Char) :
    Silmaril.Wasm.Wax.Lex.step (' ' :: rest) = .ok (none, 1) := by
  simp [Silmaril.Wasm.Wax.Lex.step, pure, Except.pure]

end FW

namespace FX
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT FU FV FW PRun
open Silmaril.Wasm.Wax (keywords symbols)

theorem frag_tokens : ∀ (ts : List PTok) (pos fuel : Nat) (acc : Array Silmaril.Wasm.Wax.Token),
    InProfile ts = true → 2 * ts.length + 1 ≤ fuel →
    ∃ out, Silmaril.Wasm.Wax.Lex.tokens fuel (spellChars ts) pos acc = .ok out ∧
      out.toList.map (·.tok) = acc.toList.map (·.tok) ++ ts.map PTok.frag ++ [.eof]
  | [], pos, fuel, acc, _, _ => by
    refine ⟨acc.push ⟨.eof, pos⟩, ?_, by simp⟩
    simp [spellChars, Silmaril.Wasm.Wax.Lex.tokens]
  | t :: ts, pos, fuel, acc, hp, hf => by
    simp only [InProfile, Bool.and_eq_true, List.all_cons] at hp
    obtain ⟨⟨hvt, hvs⟩, hq⟩ := hp
    have hqs : quoteSafe ts = true := by
      cases ts with
      | nil => rfl
      | cons u us => simp only [quoteSafe, Bool.and_eq_true] at hq; exact hq.2
    have hprof : InProfile ts = true := by simp [InProfile, hvs, hqs]
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by simp at hf; omega⟩
    rw [spellChars_cons]
    have hhead := head_ok hvs
    -- the token step
    have hstep : Silmaril.Wasm.Wax.Lex.step (t.text.toList ++ ' ' :: spellChars ts) =
        .ok (some t.frag, t.text.toList.length) := by
      cases t with
      | word w =>
        have := frag_step_word (rest := spellChars ts) hvt (fun e hc => by
          subst e
          obtain ⟨_, _, h3⟩ := hhead '\'' hc
          have := h3 rfl
          cases ts with
          | nil => simp at this
          | cons u us =>
            simp at this; subst this
            simp [quoteSafe] at hq)
        simpa [PTok.text, PTok.frag, String.length_toList] using this
      | ident x =>
        simp only [PTok.valid, Bool.and_eq_true, Bool.not_eq_true'] at hvt
        have hns : String.ofList x.toList ∉ fixedTokens.map (·.1) := by
          simpa [spellings] using hvt.2
        have := frag_step_ident (rest := spellChars ts) hvt.1 hns
        simpa [PTok.text, PTok.frag] using this
    have hlen : t.text.toList.length ≠ 0 := by
      obtain ⟨c0, rest, he, _⟩ := first_char hvt; simp [he]
    obtain ⟨out, hrun, hout⟩ := frag_tokens ts (pos + t.text.toList.length + 1) f
      (acc.push ⟨t.frag, pos⟩) hprof (by simp at hf ⊢; omega)
    refine ⟨out, ?_, ?_⟩
    · obtain ⟨c0, rest, he, _⟩ := first_char hvt
      rw [he]
      simp only [List.cons_append, Silmaril.Wasm.Wax.Lex.tokens]
      rw [← List.cons_append, ← he]
      simp only [hstep, Except.mapError, bind, Except.bind, hlen, ↓reduceIte]
      rw [List.drop_left]
      simp only [Silmaril.Wasm.Wax.Lex.tokens, frag_step_space, Except.mapError, bind, Except.bind,
        Nat.one_ne_zero, ↓reduceIte, List.drop_one, List.tail_cons]
      exact hrun
    · rw [hout]; simp

end FX

namespace DU

def ascii (l : List Char) : Bool := l.all (·.toNat < 128)

theorem encodeChar_ascii {c : Char} (h : c.toNat < 128) : String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  simp [String.utf8EncodeChar]; intro h'; omega

theorem toUTF8_ascii {l : List Char} (h : ascii l = true) :
    (String.ofList l).toUTF8.data.toList = l.map (fun c => c.toNat.toUInt8) := by
  simp only [String.toUTF8, String.toByteArray_ofList, List.utf8Encode]
  simp only [ascii, List.all_eq_true] at h
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [encodeChar_ascii (by simpa using h c (by simp)), ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem decode_go {b : ByteArray} {l : List Char} (hb : b.data.toList = l.map (fun c => c.toNat.toUInt8))
    (ha : ascii l = true) : ∀ n i (acc : Array (Char × Nat)), l.length - i = n →
    ∃ d, decodeUtf8.go b i acc = .ok d ∧ d.toList.map (·.1) = acc.toList.map (·.1) ++ l.drop i
  | 0, i, acc, hn => by
    refine ⟨acc, ?_, by simp [List.drop_eq_nil_of_le (show l.length ≤ i by omega)]⟩
    have hsz : b.size = l.length := by
      show b.data.size = l.length
      rw [← Array.length_toList, hb, List.length_map]
    unfold decodeUtf8.go; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  | n + 1, i, acc, hn => by
    have hsz : b.size = l.length := by
      show b.data.size = l.length
      rw [← Array.length_toList, hb, List.length_map]
    have hi : i < b.size := by omega
    have hli : i < l.length := by omega
    have hget : (b.get i hi) = l[i].toNat.toUInt8 := by
      have : b.data.toList[i]'(by simp; omega) = (l.map (fun c => c.toNat.toUInt8))[i]'(by simp; omega) := by
        simp only [hb]
      simpa [ByteArray.get] using this
    have hlt : l[i].toNat < 128 := by
      simp only [ascii, List.all_eq_true] at ha; simpa using ha l[i] (List.getElem_mem hli)
    have hnat : (b.get i hi).toNat = l[i].toNat := by
      rw [hget]; simp; omega
    unfold decodeUtf8.go
    rw [dite_eq_left_of_eq_true (eq_true hi), hnat]
    have hw : Utf8.width l[i].toNat = some 1 := by simp [Utf8.width]; omega
    rw [hw]
    have hnext : Utf8.next b i 1 = some l[i].toNat := by
      simp only [Utf8.next]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      have : b.get! i = b.get i hi := by simp [ByteArray.get!, ByteArray.get, hi]
      rw [Nat.add_zero, this, hnat]
    simp only [hnext, ite_eq_left_of_eq_true _ _ (eq_true (show 0 < 1 by omega))]
    obtain ⟨d, hd, hdl⟩ := decode_go hb ha n (i + 1) (acc.push (Char.ofNat l[i].toNat, i)) (by omega)
    refine ⟨d, hd, ?_⟩
    rw [hdl, List.drop_eq_getElem_cons hli]
    simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, Char.ofNat_toNat]

end DU

namespace TOP
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT FU FV FW PRun FX DU PR
open Silmaril.Wasm.Wax (keywords symbols)


theorem words_ascii : fixedTokens.all (fun p => p.1.toList.all (·.toNat < 128)) = true := by decide

theorem spell_ascii {ts : List PTok} (hv : ts.all PTok.valid = true) : ascii (spellChars ts) = true := by
  simp only [ascii, List.all_eq_true]
  intro c hc
  simp only [spellChars, List.mem_flatMap, List.mem_append, List.mem_singleton] at hc
  obtain ⟨t, ht, hc⟩ := hc
  have hvt := List.all_eq_true.mp hv t ht
  rcases hc with hc | rfl
  · cases t with
    | word w =>
      obtain ⟨t', _, hmem, _⟩ := lookup_mem hvt
      have := List.all_eq_true.mp words_ascii _ hmem
      simpa using List.all_eq_true.mp this c hc
    | ident x =>
      simp only [PTok.valid, Bool.and_eq_true] at hvt
      simpa using ascii_of_identText hvt.1 c hc
  · decide

theorem spellChars_length (ts : List PTok) (hv : ts.all PTok.valid = true) :
    2 * ts.length ≤ (spellChars ts).length := by
  induction ts with
  | nil => simp [spellChars]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    rw [spellChars_cons]
    obtain ⟨c0, rest, he, _⟩ := first_char hv.1
    have := ih hv.2
    simp [he]; omega

theorem frag_lex {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧
      fts.toList.map (·.tok) = ts.map PTok.frag ++ [.eof] := by
  have hv : ts.all PTok.valid = true := by
    simp only [InProfile, Bool.and_eq_true] at hp; exact hp.1
  have hl := spellChars_length ts hv
  obtain ⟨out, h, hout⟩ := frag_tokens ts 0 ((spell ts).length + 1) #[] hp
    (by simp [spell]; omega)
  exact ⟨out, by simpa [Silmaril.Wasm.Wax.lex, spell] using h, by simpa using hout⟩

theorem full_lex {ts : List PTok} (hp : InProfile ts = true) :
    ∃ lts, lexString (spell ts) = .ok lts ∧ lts.toList.map (·.tok) = ts.map PTok.full ++ [.eof] := by
  have hv : ts.all PTok.valid = true := by
    simp only [InProfile, Bool.and_eq_true] at hp; exact hp.1
  have ha := spell_ascii hv
  have hb := toUTF8_ascii ha
  obtain ⟨d, hd, hdl⟩ := decode_go (b := (spell ts).toUTF8) hb ha _ 0 #[] rfl
  have hdsize : d.size = (spellChars ts).length := by
    have := congrArg List.length hdl; simpa using this
  let src : LexSource := ⟨d.map (·.1), d.map (·.2), (spell ts).toUTF8.size⟩
  have hsrc : src.chars.toList = [] ++ spellChars ts := by simpa [src] using hdl
  obtain ⟨out, hrun, hout⟩ := run_spell src ts [] (d.size + 2) #[] hp hsrc
    (by have := spellChars_length ts hv; omega)
  refine ⟨out, ?_, by simpa using hout⟩
  simp only [lexString, lex, decodeUtf8, bind, Except.bind]
  rw [hd]
  exact hrun

end TOP

namespace RED
open PF2 PF4 PF5 PF6 PF7 PT FG FS FT FU FV FW PRun FX DU PR TOP
open Silmaril.Wasm.Wax (keywords symbols)
open Silmaril.Wasm.Wax.Full.Fragment

theorem translate_frag (t : PTok) : translate t.frag = t.full := by
  cases t with
  | word w => simp only [PTok.frag, fragWord]; split <;> rfl
  | ident x => rfl

theorem lex_translate {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts lts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧ lexString (spell ts) = .ok lts ∧
      lts.toList.map (·.tok) = (fts.toList.map (·.tok)).map translate := by
  obtain ⟨fts, hf, hfm⟩ := frag_lex hp
  obtain ⟨lts, hl, hlm⟩ := full_lex hp
  refine ⟨fts, lts, hf, hl, ?_⟩
  rw [hlm, hfm]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left; intro t _; exact (translate_frag t).symm


theorem agrees_iff {ts : List PTok} (hp : InProfile ts = true) :
    ∃ fts lts, Silmaril.Wasm.Wax.lex (spell ts) = .ok fts ∧ lexString (spell ts) = .ok lts ∧
      (ParserAgreesOn (spell ts) ↔ TokenGrammarAgrees fts lts) := by
  obtain ⟨fts, lts, hf, hl, _⟩ := lex_translate hp
  refine ⟨fts, lts, hf, hl, ?_⟩
  have h1 : Silmaril.Wasm.Wax.parseString (spell ts) = Silmaril.Wasm.Wax.parseTokens fts := by
    simp [Silmaril.Wasm.Wax.parseString, hf, bind, Except.bind]
  have h2 : Silmaril.Wasm.Wax.Full.parseString (spell ts) = Silmaril.Wasm.Wax.Full.parseTokens lts := by
    simp only [lexString] at hl
    simp only [Silmaril.Wasm.Wax.Full.parseString, Silmaril.Wasm.Wax.Full.parseBytes, hl]
  simp only [ParserAgreesOn, TokenGrammarAgrees, h1, h2]

end RED

end Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
