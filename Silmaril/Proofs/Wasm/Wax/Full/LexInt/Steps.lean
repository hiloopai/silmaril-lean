module

public import Silmaril.Proofs.Wasm.Wax.Full.LexInt

@[expose] public section

/-! # Production `Lex.step` lemmas with an arbitrary follower

`Fragment/ParseProfile` proves the production `Lex.step` for tokens followed by a space. These
lemmas allow any follower scalar `c`; every longest-match competitor is bounded through
`best_of_split`, and the conditions that depend on the concrete spelling and follower (no longer
fixed spelling starts with the token followed by `c`, and the identifier rule's length) are
explicit hypotheses, decidable where they are used.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Proofs
open PF PF2 PF3 PF4 PF5 PF8 PR

/-! ## Scalars of a split source -/

section Split

variable {cs : Array Char} {pre w post : List Char} {c : Char}

theorem at_word (h : cs.toList = pre ++ w ++ c :: post) :
    ∀ k < w.length, cs[pre.length + k]? = w[k]? := by
  intro k hk
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hk]

theorem at_follow (h : cs.toList = pre ++ w ++ c :: post) :
    cs[pre.length + w.length]? = some c := by
  rw [getElem?_arr, h, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_right (by omega)]
  simp

theorem at_lt (h : cs.toList = pre ++ w ++ c :: post) : pre.length + w.length < cs.size := by
  have := congrArg List.length h
  simp at this
  omega

theorem at_first {c0 : Char} {rest : List Char}
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) :
    cs[pre.length]? = some c0 := by
  simpa using at_word h 0 (by simp)

theorem at_second {c0 : Char} {rest : List Char}
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) :
    cs[pre.length + 1]? = some ((rest ++ [c]).head?.getD c) := by
  cases rest with
  | nil => simpa using at_follow h
  | cons r rs => simpa using at_word h 1 (by simp)

end Split

/-! ## First-scalar facts (`ParseProfile.Start`) without a space follower -/

/-- Scalars that start no trivia, string, char or numeric rule, and are not `/`. -/
def PlainStart (c0 : Char) : Bool :=
  c0 != ' ' && c0 != '\t' && c0 != '\r' && c0 != '\n' && c0 != '"' && c0 != '\'' &&
    !isDigit c0 && c0 != '/' && c0 != 'n'

theorem start_of_plain {cs : Array Char} {i : Nat} {c0 c1 : Char} (h0 : cs[i]? = some c0)
    (h1 : cs[i + 1]? = some c1) (hp : PlainStart c0 = true) (hbs : c1 ≠ '\\') :
    Start cs i c0 := by
  simp only [PlainStart, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1', h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hp
  exact ⟨h0, ⟨h1', h2, h3, h4⟩, h5, by simpa using h7, fun e => absurd e h8,
    by rw [h1]; simpa using hbs, fun e => absurd e h6⟩

theorem nan_nil_of {cs : Array Char} {i : Nat} {c0 : Char} (h0 : cs[i]? = some c0)
    (hn : c0 ≠ 'n') : Re.lit "nan:0x" cs i = [] :=
  lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, h0]; simpa using hn)

/-! ## Fixed spellings -/

/-- No fixed spelling longer than `w` starts with `w` followed by `c`. -/
def NoLonger (w : List Char) (c : Char) : Bool :=
  fixedTokens.all fun p =>
    decide (p.1.toList.length ≤ w.length) || !(w ++ [c]).isPrefixOf p.1.toList

theorem fixed_bound {cs : Array Char} {pre w post : List Char} {c : Char}
    (h : cs.toList = pre ++ w ++ c :: post) (hl : NoLonger w c = true)
    {s : String} {t : Token} (hmem : (s, t) ∈ fixedTokens) {m : Nat}
    (hm : ruleMatch cs pre.length (.fixed s t) = some m) :
    m ≤ w.length ∧ (m = w.length → s.toList = w) := by
  obtain ⟨rfl, hk⟩ := fixed_match hm
  have hall := List.all_eq_true.mp hl (s, t) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  have hagree : ∀ k < s.toList.length, s.toList[k]? = (w ++ [c] ++ post)[k]? := by
    intro k hk'
    rw [← hk k hk', getElem?_arr, h]
    simp [List.append_assoc, List.getElem?_append_right]
  constructor
  · refine Nat.le_of_not_lt fun hlt => ?_
    rcases hall with hall | hall
    · omega
    · apply absurd hall
      rw [Bool.not_eq_false]
      rw [List.isPrefixOf_iff_prefix]
      refine List.prefix_iff_eq_take.mpr (List.ext_getElem? fun k => ?_)
      by_cases hk2 : k < w.length + 1
      · rw [List.getElem?_take, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hk2)),
          hagree k (by omega)]
        simp only [List.append_assoc, List.singleton_append]
        by_cases hkw : k < w.length
        · rw [List.getElem?_append_left hkw, List.getElem?_append_left hkw]
        · have hke : k = w.length := by omega
          subst hke; simp
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_take]
        simp; omega
  · intro hlen
    apply List.ext_getElem?
    intro k
    by_cases hk2 : k < w.length
    · rw [hagree k (by omega)]; simp [List.getElem?_append_left hk2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem fixed_some' {cs : Array Char} {pre w post : List Char} {c : Char}
    (h : cs.toList = pre ++ w ++ c :: post) {s : String} {t : Token} (hs : s.toList = w) :
    ruleMatch cs pre.length (.fixed s t) = some w.length := by
  simp only [ruleMatch]
  rw [lit_eq, ite_eq_left_of_eq_true _ _ (eq_true ?_)]
  · simp [hs]
  · rw [List.all_eq_true]; intro k hk
    have hk' : k < w.length := by simpa [hs] using hk
    simp [at_word h k hk', hs]

/-! ## The identifier rule -/

/-- The identifier rule's length is at most the token's: either it does not start an identifier,
or the token is an identifier run ended by `c`. -/
def IdentShort (w : List Char) (c : Char) : Bool :=
  match w with
  | c0 :: rest => (!idStart c0 && c0 != '_') || (idStart c0 && rest.all idCont && !idCont c)
  | [] => false

theorem ident_run {cs : Array Char} {pre post : List Char} {c c0 : Char} {rest : List Char}
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false) :
    ruleMatch cs pre.length .ident = some (c0 :: rest).length := by
  simp only [ruleMatch, at_first h, hs, ↓reduceIte]
  rw [runLen_eq (k := rest.length) (fun k hk => ⟨rest[k], by
      have := at_word h (k + 1) (by simp; omega)
      rw [show pre.length + 1 + k = pre.length + (k + 1) by omega, this]; simp,
      List.all_eq_true.mp hr _ (List.getElem_mem hk)⟩)
    (fun c' hc' => by
      have := at_follow h
      rw [show pre.length + 1 + rest.length = pre.length + (c0 :: rest).length by simp; omega,
        this] at hc'
      cases hc'; exact hc)]
  simp; omega

theorem ident_le_of_short {cs : Array Char} {pre w post : List Char} {c : Char}
    (h : cs.toList = pre ++ w ++ c :: post) (hid : IdentShort w c = true) {m : Nat}
    (hm : ruleMatch cs pre.length .ident = some m) : m ≤ w.length := by
  match w, h, hid with
  | c0 :: rest, h, hid =>
    simp only [IdentShort, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at hid
    rcases hid with ⟨hs, hu⟩ | ⟨⟨hs, hr⟩, hc⟩
    · simp [ruleMatch, at_first h, hs, hu] at hm
    · rw [ident_run h hs hr hc] at hm; cases hm; exact Nat.le_refl _

/-! ## A fixed spelling with an arbitrary follower -/

theorem not_mem_spellings_before {A B : List (String × Token)} {s : String} {t : Token}
    (hAB : fixedTokens = A ++ (s, t) :: B) {s' : String} {t' : Token} (h' : (s', t') ∈ A) :
    s' ≠ s := by
  intro e
  subst e
  have hn := fixed_nodup
  rw [hAB, List.map_append, List.map_cons] at hn
  exact (List.nodup_append.mp hn).2.2 _ (List.mem_map.mpr ⟨_, h', rfl⟩) _ (List.mem_cons_self) rfl

theorem rules_split {A B : List (String × Token)} {s : String} {t : Token}
    (hAB : fixedTokens = A ++ (s, t) :: B) :
    rules = ([.white, .newline, .lineComment, .blockComment] ++ A.map fx) ++ .fixed s t ::
      (B.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex, .eof, .complX, .any]) := by
  rw [rules_eq, hAB]; simp [fx]

theorem best_fixed {cs : Array Char} {pre post rest : List Char} {c c0 : Char}
    {s : String} {t : Token} (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) :
    best cs pre.length = some (.fixed s t, (c0 :: rest).length) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
  have hst := start_of_plain (at_first h) (at_second h) hp hbs
  have hc0n : c0 ≠ 'n' := by
    simp only [PlainStart, Bool.and_eq_true, bne_iff_ne] at hp; exact hp.2
  have hlen : 1 ≤ (c0 :: rest).length := by simp
  have hlt : pre.length < cs.size := by have := at_lt h; omega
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
    rcases hr with ⟨⟨s', t'⟩, hmB, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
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

/-- **A fixed spelling `w` followed by `c`.** -/
theorem step_fixed {src : LexSource} {pre post rest : List Char} {c c0 : Char}
    {s : String} {t : Token} (hs : s.toList = c0 :: rest) (hmem : (s, t) ∈ fixedTokens)
    (h : src.chars.toList = pre ++ (c0 :: rest) ++ c :: post) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hl : NoLonger (c0 :: rest) c = true)
    (hid : IdentShort (c0 :: rest) c = true) :
    Lex.step src pre.length =
      .ok (some ⟨t, src.loc pre.length (pre.length + (c0 :: rest).length)⟩,
        pre.length + (c0 :: rest).length) := by
  simp only [Lex.step, best_fixed hs hmem h hp hbs hl hid]

/-! ## Rules that do not fire at a first scalar -/

section FirstScalar

variable {cs : Array Char} {i : Nat} {c0 : Char}

theorem white_none' (h0 : cs[i]? = some c0) (h1 : c0 ≠ ' ') (h2 : c0 ≠ '\t') :
    ruleMatch cs i .white = none := by
  simp only [ruleMatch]
  rw [runLen_eq (k := 0) (fun _ h => by omega) (fun c hc => by
    rw [Nat.add_zero, h0] at hc; cases hc; simp [h1, h2])]
  simp

theorem newline_none' (h0 : cs[i]? = some c0) (h1 : c0 ≠ '\r') (h2 : c0 ≠ '\n') :
    ruleMatch cs i .newline = none := by
  simp [ruleMatch, h0, h1, h2]

theorem lineComment_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '/') :
    ruleMatch cs i .lineComment = none := by
  simp [ruleMatch, h0, h]

theorem blockComment_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '/') :
    ruleMatch cs i .blockComment = none := by
  simp [ruleMatch, h0, h]

theorem fixed_none' (h0 : cs[i]? = some c0) {s : String} {t : Token} {d : Char}
    {ds : List Char} (hs : s.toList = d :: ds) (hd : d ≠ c0) :
    ruleMatch cs i (.fixed s t) = none := by
  simp only [ruleMatch]
  rw [lit_nil_of_ne (k := 0) (by simp [hs]) (by rw [Nat.add_zero, h0, hs]; simpa using hd.symm)]
  rfl

theorem num_nil' (h0 : cs[i]? = some c0) (hd : isDigit c0 = false) : num cs i = [] :=
  seq_nil (sat_nil (fun c hc => by rw [h0] at hc; cases hc; exact hd))

theorem lit0x_nil'' (h0 : cs[i]? = some c0) (hd : isDigit c0 = false) : Re.lit "0x" cs i = [] :=
  lit_nil_of_ne (k := 0) (by decide) (by
    rw [Nat.add_zero, h0]; intro he
    have : c0 = '0' := by simpa using he
    subst this; exact absurd hd (by decide))

theorem int_none' (h0 : cs[i]? = some c0) (hd : isDigit c0 = false) :
    ruleMatch cs i .int = none := by
  simp only [ruleMatch]
  exact longest_none (alt_nil (num_nil' h0 hd) (seq_nil (lit0x_nil'' h0 hd)))

theorem float_none' (h0 : cs[i]? = some c0) (hd : isDigit c0 = false) (hn : c0 ≠ 'n') :
    ruleMatch cs i .float = none := by
  simp only [ruleMatch]
  apply longest_none
  apply alt_nil
  · exact alt_nil (seq_nil (num_nil' h0 hd)) (seq_nil (num_nil' h0 hd))
  · exact alt_nil (alt_nil (seq_nil (lit0x_nil'' h0 hd)) (seq_nil (lit0x_nil'' h0 hd)))
      (seq_nil (nan_nil_of h0 hn))

theorem ident_none' (h0 : cs[i]? = some c0) (hs : idStart c0 = false) (hu : c0 ≠ '_') :
    ruleMatch cs i .ident = none := by
  simp [ruleMatch, h0, hs, hu]

theorem string_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '"') : ruleMatch cs i .string = none := by
  simp [ruleMatch, h0, h]

theorem charPlain_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '\'') :
    ruleMatch cs i .charPlain = none := by
  simp only [ruleMatch, h0]; split <;> simp_all

theorem charEscape_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '\'') :
    ruleMatch cs i .charEscape = none := by
  simp only [ruleMatch, h0]; split <;> simp_all

theorem charUnicode_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '\'') :
    ruleMatch cs i .charUnicode = none := by
  simp only [ruleMatch]
  rw [lit_nil_of_ne (k := 0) (by decide) (by rw [Nat.add_zero, h0]; simpa using h)]
  simp

theorem charHex_none' (h0 : cs[i]? = some c0) (h : c0 ≠ '\'') :
    ruleMatch cs i .charHex = none := by
  simp only [ruleMatch, h0]; split <;> simp_all

theorem eof_none' (h0 : cs[i]? = some c0) : ruleMatch cs i .eof = none := by
  have hi : i < cs.size := by
    rcases Nat.lt_or_ge i cs.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at h0
  simp only [ruleMatch]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

end FirstScalar

/-- No fixed spelling starts with `c0` (and none is empty). -/
def NoFixedHead (c0 : Char) : Bool :=
  fixedTokens.all fun p => match p.1.toList with
    | d :: _ => d != c0
    | [] => false

theorem fixed_none_of_head {cs : Array Char} {i : Nat} {c0 : Char} (h0 : cs[i]? = some c0)
    (hh : NoFixedHead c0 = true) {s : String} {t : Token} (hmem : (s, t) ∈ fixedTokens) :
    ruleMatch cs i (.fixed s t) = none := by
  have := List.all_eq_true.mp hh (s, t) hmem
  simp only at this
  split at this
  · rename_i d ds hds
    exact fixed_none' h0 hds (by simpa using this)
  · cases this

/-! ## Identifiers -/

theorem best_ident' {cs : Array Char} {pre post rest : List Char} {c c0 : Char}
    (h : cs.toList = pre ++ (c0 :: rest) ++ c :: post) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hns : String.ofList (c0 :: rest) ∉ fixedTokens.map (·.1))
    (hl : NoLonger (c0 :: rest) c = true) :
    best cs pre.length = some (.ident, (c0 :: rest).length) := by
  have hst := start_of_plain (at_first h) (at_second h) hp hbs
  have hc0n : c0 ≠ 'n' := by
    simp only [PlainStart, Bool.and_eq_true, bne_iff_ne] at hp; exact hp.2
  have hlen : 1 ≤ (c0 :: rest).length := by simp
  apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float])
    (post := [.string, .charPlain, .charEscape, .charUnicode, .charHex, .eof, .complX, .any])
    (by rw [rules_eq]; simp) (ident_run h hs hr hc)
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl | rfl
    · rw [white_none hst] at hm; cases hm
    · rw [newline_none hst] at hm; cases hm
    · rw [lineComment_none hst] at hm; cases hm
    · rw [blockComment_none hst] at hm; cases hm
    · obtain ⟨hle, heq⟩ := fixed_bound h hl hmem' hm
      refine Nat.lt_of_le_of_ne hle fun e => hns ?_
      rw [← heq e, String.ofList_toList]
      exact List.mem_map.mpr ⟨_, hmem', rfl⟩
    · rw [int_none hst] at hm; cases hm
    · rw [PF3.float_none hst (nan_nil_of (at_first h) hc0n)] at hm; cases hm
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [string_none hst] at hm; cases hm
    · rw [charPlain_none hst] at hm; cases hm
    · rw [charEscape_none hst] at hm; cases hm
    · rw [charUnicode_none hst] at hm; cases hm
    · rw [charHex_none hst] at hm; cases hm
    · rw [eof_none hst] at hm; cases hm
    · exact Nat.le_trans (complX_le hm) hlen
    · exact Nat.le_trans (any_le hm) hlen

/-- **An ASCII identifier `x` followed by `c`.** -/
theorem step_ident' {src : LexSource} {pre post rest : List Char} {c c0 : Char}
    (h : src.chars.toList = pre ++ (c0 :: rest) ++ c :: post) (hp : PlainStart c0 = true)
    (hbs : (rest ++ [c]).head?.getD c ≠ '\\') (hs : idStart c0 = true)
    (hr : rest.all idCont = true) (hc : idCont c = false)
    (hascii : (c0 :: rest).all (·.toNat < 128) = true)
    (hns : String.ofList (c0 :: rest) ∉ fixedTokens.map (·.1))
    (hl : NoLonger (c0 :: rest) c = true) :
    Lex.step src pre.length =
      .ok (some ⟨.ident (String.ofList (c0 :: rest)),
        src.loc pre.length (pre.length + (c0 :: rest).length)⟩,
        pre.length + (c0 :: rest).length) := by
  have hb := best_ident' h hp hbs hs hr hc hns hl
  have hext := extract_of_list (post := c :: post) h
  have hinv : invalidIdentChar (c0 :: rest) = none :=
    invalid_ascii_go _ 0 true (fun d hd => by simpa using List.all_eq_true.mp hascii d hd)
  simp only [Lex.step, hb, hext, hinv]

/-! ## Spaces, newlines, end of input -/

theorem best_spaces {cs : Array Char} {pre post : List Char} {c : Char} {n : Nat} (hn : 0 < n)
    (h : cs.toList = pre ++ List.replicate n ' ' ++ c :: post) (hc1 : c ≠ ' ') (hc2 : c ≠ '\t') :
    best cs pre.length = some (.white, n) := by
  have h0 : cs[pre.length]? = some ' ' := by
    have := at_word h 0 (by simpa using hn); simpa [List.getElem?_replicate, hn] using this
  have hrun : ruleMatch cs pre.length .white = some n := by
    simp only [ruleMatch]
    rw [runLen_eq (k := n) (fun k hk => ⟨' ', by
        have := at_word h k (by simpa using hk); simpa [List.getElem?_replicate, hk] using this,
        by decide⟩)
      (fun c' hc' => by
        have := at_follow h
        simp only [List.length_replicate] at this
        rw [this] at hc'; cases hc'; simp [hc1, hc2])]
    simp [hn]
  apply best_of_split (pre := []) (post := [.newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex, .eof, .complX, .any]) (by rw [rules_eq]; simp) hrun
  · intro r hr; simp at hr
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp only [fx] at hm)
    all_goals first
      | (rw [newline_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [lineComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [blockComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [fixed_none_of_head h0 (by decide) hmem'] at hm; cases hm)
      | (rw [int_none' h0 (by decide)] at hm; cases hm)
      | (rw [float_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [ident_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [string_none' h0 (by decide)] at hm; cases hm)
      | (rw [charPlain_none' h0 (by decide)] at hm; cases hm)
      | (rw [charEscape_none' h0 (by decide)] at hm; cases hm)
      | (rw [charUnicode_none' h0 (by decide)] at hm; cases hm)
      | (rw [charHex_none' h0 (by decide)] at hm; cases hm)
      | (rw [eof_none' h0] at hm; cases hm)
      | exact Nat.le_trans (complX_le hm) hn
      | exact Nat.le_trans (any_le hm) hn

/-- **A run of `n ≥ 1` spaces** followed by a scalar that is not a space or tab: skipped. -/
theorem step_spaces {src : LexSource} {pre post : List Char} {c : Char} {n : Nat} (hn : 0 < n)
    (h : src.chars.toList = pre ++ List.replicate n ' ' ++ c :: post) (hc1 : c ≠ ' ')
    (hc2 : c ≠ '\t') : Lex.step src pre.length = .ok (none, pre.length + n) := by
  simp only [Lex.step, best_spaces hn h hc1 hc2]

theorem best_newline {cs : Array Char} {pre post : List Char}
    (h : cs.toList = pre ++ ['\n'] ++ post) : best cs pre.length = some (.newline, 1) := by
  have h0 : cs[pre.length]? = some '\n' := by
    rw [getElem?_arr, h]; simp
  have hrun : ruleMatch cs pre.length .newline = some 1 := by simp [ruleMatch, h0]
  apply best_of_split (pre := [.white]) (post := [.lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident, .string, .charPlain, .charEscape, .charUnicode,
        .charHex, .eof, .complX, .any]) (by rw [rules_eq]; simp) hrun
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; rw [white_none' h0 (by decide) (by decide)] at hm; cases hm
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (try simp only [fx] at hm)
    all_goals first
      | (rw [lineComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [blockComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [fixed_none_of_head h0 (by decide) hmem'] at hm; cases hm)
      | (rw [int_none' h0 (by decide)] at hm; cases hm)
      | (rw [float_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [ident_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [string_none' h0 (by decide)] at hm; cases hm)
      | (rw [charPlain_none' h0 (by decide)] at hm; cases hm)
      | (rw [charEscape_none' h0 (by decide)] at hm; cases hm)
      | (rw [charUnicode_none' h0 (by decide)] at hm; cases hm)
      | (rw [charHex_none' h0 (by decide)] at hm; cases hm)
      | (rw [eof_none' h0] at hm; cases hm)
      | exact complX_le hm
      | exact any_le hm

/-- **A newline** (`\n`): skipped. -/
theorem step_newline {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ ['\n'] ++ post) :
    Lex.step src pre.length = .ok (none, pre.length + 1) := by
  simp only [Lex.step, best_newline h]

/-- **End of input**, with its exact location. -/
theorem step_eof' {src : LexSource} {i : Nat} (h : i = src.chars.size) :
    Lex.step src i = .ok (some ⟨.eof, src.loc i i⟩, i) := by
  simp only [Lex.step, best_eof h, Nat.add_zero]

/-! ## String literals -/

theorem string_scan {src : LexSource} : ∀ (body pre post : List Char) (acc : Array UInt8),
    src.chars.toList = pre ++ body ++ '"' :: post → body.all isStringChar = true →
    Lex.string src pre.length acc =
      .ok (acc ++ (body.flatMap utf8Bytes).toArray, pre.length + body.length + 1)
  | [], pre, post, acc, h, _ => by
    have hlt : pre.length < src.chars.size := by have := at_lt (w := []) h; simpa using this
    have hq : src.chars[pre.length] = '"' := by
      have := at_follow (w := []) h
      simp only [List.length_nil, Nat.add_zero] at this
      simpa [hlt] using this
    rw [Lex.string]
    simp [hlt, hq]
  | d :: body, pre, post, acc, h, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hlt : pre.length < src.chars.size := by have := at_lt h; simp at this; omega
    have hd : src.chars[pre.length] = d := by
      have := at_word h 0 (by simp)
      simpa [hlt] using this
    have hdq : (d == '"') = false := by
      have := hall.1; simp only [isStringChar, Bool.and_eq_true, bne_iff_ne] at this
      simpa using this.1.2
    rw [Lex.string]
    simp only [hlt, ↓reduceDIte, hd, hdq, Bool.false_eq_true, ↓reduceIte, hall.1]
    rw [show pre.length + 1 = (pre ++ [d]).length by simp]
    rw [string_scan body (pre ++ [d]) post (acc ++ (utf8Bytes d).toArray) (by rw [h]; simp)
      hall.2]
    simp [Array.append_assoc]
    omega

theorem best_string {cs : Array Char} {pre post : List Char} {c1 : Char}
    (h : cs.toList = pre ++ ['"'] ++ c1 :: post) :
    best cs pre.length = some (.string, 1) := by
  have h0 : cs[pre.length]? = some '"' := at_first (rest := []) h
  have hrun : ruleMatch cs pre.length .string = some 1 := by simp [ruleMatch, h0]
  apply best_of_split (pre := [.white, .newline, .lineComment, .blockComment] ++
      fixedTokens.map fx ++ [.int, .float, .ident])
    (post := [.charPlain, .charEscape, .charUnicode, .charHex, .eof, .complX, .any])
    (by rw [rules_eq]; simp) hrun
  · intro r hr m hm
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | ⟨⟨s', t'⟩, hmem', rfl⟩) | rfl | rfl | rfl
    all_goals (try simp only [fx] at hm)
    all_goals first
      | (rw [white_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [newline_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [lineComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [blockComment_none' h0 (by decide)] at hm; cases hm)
      | (rw [fixed_none_of_head h0 (by decide) hmem'] at hm; cases hm)
      | (rw [int_none' h0 (by decide)] at hm; cases hm)
      | (rw [float_none' h0 (by decide) (by decide)] at hm; cases hm)
      | (rw [ident_none' h0 (by decide) (by decide)] at hm; cases hm)
  · intro r hr m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [charPlain_none' h0 (by decide)] at hm; cases hm)
      | (rw [charEscape_none' h0 (by decide)] at hm; cases hm)
      | (rw [charUnicode_none' h0 (by decide)] at hm; cases hm)
      | (rw [charHex_none' h0 (by decide)] at hm; cases hm)
      | (rw [eof_none' h0] at hm; cases hm)
      | exact complX_le hm
      | exact any_le hm

/-- **A string literal** `"body"` of plain scalars: one `STRING` token of the body's UTF-8 bytes,
located from the opening to past the closing quote. -/
theorem step_string {src : LexSource} {pre post : List Char} {d : Char} {ds : List Char}
    (h : src.chars.toList = pre ++ ['"'] ++ (d :: ds) ++ '"' :: post)
    (hall : (d :: ds).all isStringChar = true) :
    Lex.step src pre.length =
      .ok (some ⟨.string ((d :: ds).flatMap utf8Bytes),
        src.loc pre.length (pre.length + (d :: ds).length + 2)⟩,
        pre.length + (d :: ds).length + 2) := by
  have hd : d ≠ '\\' := by
    have := (List.all_eq_true.mp hall) d (by simp)
    simp only [isStringChar, Bool.and_eq_true, bne_iff_ne] at this; exact this.2
  have hb := best_string (pre := pre) (c1 := d) (post := ds ++ '"' :: post) (by rw [h]; simp)
  have hs := string_scan (src := src) (d :: ds) (pre ++ ['"']) post #[] (by rw [h]) hall
  simp only [List.length_append, List.length_singleton] at hs
  simp only [Lex.step, hb, hs, bind, Except.bind]
  simp [Nat.add_assoc, Nat.add_comm 1]

end Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
