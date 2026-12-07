module

public import Silmaril.Formats.SExp.EncodingWatFullLexer
public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs

@[expose] public section

/-! # Proofs: the full WAT lexer reads Wax's quoted strings back to their bytes -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.QuoteLexFull

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full.Escape

/-- What a string-body read returns, without its spelling. -/
def proj {cs : Chars} (t : StringTail cs) : List UInt8 × Chars := (t.bytes, t.rest)

theorem fuel_quote (f : Nat) (rest : Chars) :
    (fullStrBodyFuel? (f + 1) ('"' :: rest)).map proj = some ([], rest) := by
  simp [fullStrBodyFuel?, proj]

theorem hexDigit_facts : ∀ n, n < 16 →
    hexDigit n ≠ 't' ∧ hexDigit n ≠ 'n' ∧ hexDigit n ≠ 'r' ∧ hexDigit n ≠ '"' ∧
    hexDigit n ≠ '\\' ∧ hexDigit n ≠ '\'' ∧ hexDigit n ≠ 'u' ∧ IsHexDigit (hexDigit n) ∧
    Silmaril.Formats.SExpEncoding.hexVal (hexDigit n) = n := by
  decide

theorem escapeTail_hex2 (h₁ h₂ : Char) (r : Chars) (hm : mnemonic? h₁ = none) (hu : h₁ ≠ 'u')
    (hd : IsHexDigit h₁ ∧ IsHexDigit h₂) :
    (escapeTail? (h₁ :: h₂ :: r)).map (fun e => (e.bytes, e.rest)) =
      some ([UInt8.ofNat (16 * hexVal h₁ + hexVal h₂)], r) := by
  unfold escapeTail?
  simp only [hm]
  split
  · rename_i h; simp only [List.cons.injEq] at h; exact absurd h.1 hu
  · rename_i h; simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [hd]
  · rename_i h; exact absurd rfl (h _ _ _)

theorem mnemonic_hexDigit (n : Nat) (h : n < 16) : mnemonic? (hexDigit n) = none := by
  have : ∀ n, n < 16 → mnemonic? (hexDigit n) = none := by decide
  exact this n h

theorem escapeTail_hex (x : UInt8) (r : Chars) :
    (escapeTail? (hexDigit (x.toNat / 16) :: hexDigit (x.toNat % 16) :: r)).map
      (fun e => (e.bytes, e.rest)) = some ([x], r) := by
  have h1 : x.toNat / 16 < 16 := by have := x.toNat_lt; omega
  have h2 : x.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨-, -, -, -, -, -, a7, a8, a9⟩ := hexDigit_facts _ h1
  obtain ⟨-, -, -, -, -, -, -, b8, b9⟩ := hexDigit_facts _ h2
  have hx : UInt8.ofNat (16 * (x.toNat / 16) + x.toNat % 16) = x := by
    have : 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat := by omega
    rw [this]; simp
  rw [escapeTail_hex2 _ _ r (mnemonic_hexDigit _ h1) a7 ⟨a8, b8⟩, a9, b9, hx]

/-- One escape step: `\\` then an escape tail with known bytes and rest. -/
theorem fuel_escape (fuel : Nat) (r : Chars) (bs : List UInt8) (r' : Chars)
    (he : (escapeTail? r).map (fun e => (e.bytes, e.rest)) = some (bs, r')) :
    (fullStrBodyFuel? (fuel + 1) ('\\' :: r)).map proj =
      ((fullStrBodyFuel? fuel r').map proj).map (fun p => (bs ++ p.1, p.2)) := by
  obtain ⟨e, he1, he2⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at he2
  obtain ⟨rfl, rfl⟩ := he2
  rw [fullStrBodyFuel?]
  simp only [show ('\\' : Char) ≠ '"' from by decide, ↓reduceDIte, he1]
  rcases hf : fullStrBodyFuel? fuel e.rest with _ | tl <;> simp [hf, proj, bind, Option.bind]

theorem fuel_plain (fuel : Nat) (c : Char) (r : Chars) (hp : PlainStrChar c) :
    (fullStrBodyFuel? (fuel + 1) (c :: r)).map proj =
      ((fullStrBodyFuel? fuel r).map proj).map (fun p => (charUtf8 c ++ p.1, p.2)) := by
  have hq : c ≠ '"' := hp.2.2.1
  have hb : c ≠ '\\' := hp.2.2.2
  rw [fullStrBodyFuel?]
  simp only [hq, hb, hp, ↓reduceDIte]
  rcases fullStrBodyFuel? fuel r with _ | tl <;> simp [proj, bind, Option.bind]

theorem fuel_hexBytes (rest : Chars) : ∀ (l : List UInt8) (fuel : Nat),
    l.length + 1 ≤ fuel →
      (fullStrBodyFuel? fuel (l.flatMap hexByte ++ '"' :: rest)).map proj = some (l, rest)
  | [], fuel, h => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp only [List.length_nil] at h; omega⟩
    rw [List.flatMap_nil, List.nil_append]
    exact fuel_quote f rest
  | x :: l, fuel, h => by
    simp only [List.length_cons] at h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, List.append_assoc]
    show (fullStrBodyFuel? (f + 1) ('\\' :: hexDigit (x.toNat / 16) :: hexDigit (x.toNat % 16) ::
      (l.flatMap hexByte ++ '"' :: rest))).map proj = _
    rw [fuel_escape f _ [x] (l.flatMap hexByte ++ '"' :: rest) (escapeTail_hex x _),
      fuel_hexBytes rest l f (by omega)]
    rfl

theorem fuel_esc (fuel : Nat) (c e : Char) (r : Chars)
    (he : (escapeTail? (e :: r)).map (fun t => (t.bytes, t.rest)) =
      some (String.utf8EncodeChar c, r)) :
    (fullStrBodyFuel? (fuel + 1) ('\\' :: e :: r)).map proj =
      ((fullStrBodyFuel? fuel r).map proj).map
        (fun p => (String.utf8EncodeChar c ++ p.1, p.2)) :=
  fuel_escape fuel (e :: r) _ r he

theorem fuel_escChar (fuel : Nat) (c : Char) (h : needsHex c = false) (r : Chars) :
    (fullStrBodyFuel? (fuel + 1) (escChar c ++ r)).map proj =
      ((fullStrBodyFuel? fuel r).map proj).map
        (fun p => (String.utf8EncodeChar c ++ p.1, p.2)) := by
  by_cases ht : c = '\t'
  · subst ht; exact fuel_esc fuel _ 't' r rfl
  by_cases hn : c = '\n'
  · subst hn; exact fuel_esc fuel _ 'n' r rfl
  by_cases hr : c = '\r'
  · subst hr; exact fuel_esc fuel _ 'r' r rfl
  by_cases hq : c = '"'
  · subst hq; exact fuel_esc fuel _ '"' r rfl
  by_cases hb : c = '\\'
  · subst hb; exact fuel_esc fuel _ '\\' r rfl
  have hlo : ¬ c.toNat < 32 := by
    intro hlt
    simp [needsHex, hlt, ht, hn, hr] at h
  have h127 : c.toNat ≠ 127 := by
    intro he
    simp [needsHex, he] at h
  have hc : escChar c = [c] := by simp [escChar, ht, hn, hr, hq, hb]
  rw [hc, List.singleton_append, fuel_plain fuel c r ⟨by omega, h127, hq, hb⟩, charUtf8_eq]

theorem escChar_ne (c : Char) : escChar c ≠ [] := by
  unfold escChar; split_ifs <;> simp

theorem fuel_escChars (rest : Chars) : ∀ (l : List Char), l.any needsHex = false →
    ∀ fuel, (l.flatMap escChar).length + 1 ≤ fuel →
      (fullStrBodyFuel? fuel (l.flatMap escChar ++ '"' :: rest)).map proj =
        some (l.flatMap String.utf8EncodeChar, rest)
  | [], _, fuel, h => by
    simp only [List.flatMap_nil, List.length_nil] at h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_nil, List.nil_append]
    exact fuel_quote f rest
  | c :: l, hl, fuel, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hl
    have hne := escChar_ne c
    have hlen : 1 ≤ (escChar c).length := List.length_pos_iff.mpr hne
    simp only [List.flatMap_cons, List.length_append] at h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [List.flatMap_cons, List.append_assoc, fuel_escChar f c hl.1,
      fuel_escChars rest l hl.2 f (by omega)]
    simp [List.flatMap_cons]

theorem hexBytes_length (l : List UInt8) : (l.flatMap hexByte).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, hexByte]; simp; omega

theorem fuel_escapeChars (b : ByteArray) (rest : Chars) (fuel : Nat)
    (hf : (escapeChars b).length + 1 ≤ fuel) :
    (fullStrBodyFuel? fuel (escapeChars b ++ '"' :: rest)).map proj =
      some (b.data.toList, rest) := by
  rcases hd : b.utf8Decode? with _ | cs
  · have he : escapeChars b = b.data.toList.flatMap hexByte := by simp [escapeChars, hd]
    rw [he] at hf ⊢
    rw [hexBytes_length] at hf
    exact fuel_hexBytes rest _ _ (by omega)
  · by_cases hany : cs.toList.any needsHex = true
    · have he : escapeChars b = b.data.toList.flatMap hexByte := by simp [escapeChars, hd, hany]
      rw [he] at hf ⊢
      rw [hexBytes_length] at hf
      exact fuel_hexBytes rest _ _ (by omega)
    · have he : escapeChars b = cs.toList.flatMap escChar := by simp [escapeChars, hd, hany]
      rw [he] at hf ⊢
      rw [fuel_escChars rest _ (Bool.eq_false_iff.mpr hany) _ hf]
      have hsome : b.utf8Decode?.isSome := by simp [hd]
      have henc := ByteArray.utf8Encode_get_utf8Decode? (b := b) (h := hsome)
      simp only [hd, Option.get_some] at henc
      have : cs.toList.flatMap String.utf8EncodeChar = b.data.toList := by
        rw [← henc]; rfl
      rw [this]

/-- **The full string reader on Wax's escaping**: the body `escapeChars b` reads back to exactly
the bytes `b`, whichever mode the renderer chose. -/
theorem fullStrBody_escapeChars (b : ByteArray) (rest : Chars) :
    (fullStrBody? (escapeChars b ++ '"' :: rest)).map (fun t => (t.2.1, t.2.2)) =
      some (b.data.toList, rest) := by
  unfold fullStrBody?
  rw [Option.map_map]
  exact fuel_escapeChars b rest _ (by simp)

theorem quoteBytes_toList (b : ByteArray) :
    (quoteBytes b).toList = '"' :: (escapeChars b ++ ['"']) := by
  simp [quoteBytes]

/-- **The quoted-string piece of the full lexer.** Wax's rendering of any byte string below
`2 ^ 32` bytes lexes to the string atom of exactly those bytes, before whatever lexes after
it. -/
theorem lexFull_quote (p : Profile) (b : ByteArray) (hb : b.size < 2 ^ 32) (R : Chars)
    (ts : List Tok) (N : Nat) (hR : ∀ m ≥ N, lexGoFull p m R = some ts)
    (hf : followAtomB p true R = true) :
    ∀ m ≥ N + (quoteBytes b).toList.length,
      lexGoFull p m ((quoteBytes b).toList ++ R) = some (.atom (.str b.data.toList) :: ts) := by
  intro m hm
  have hl : 1 ≤ (quoteBytes b).toList.length := by simp [quoteBytes_toList]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hs := fullStrBody_escapeChars b R
  obtain ⟨⟨sp, bytes, rest⟩, hsb, hv⟩ := Option.map_eq_some_iff.mp hs
  simp only [Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have hsize : b.data.toList.length < 2 ^ 32 := by simpa using hb
  rw [quoteBytes_toList, List.cons_append, List.append_assoc, List.singleton_append]
  rw [lexGoFull]
  simp only [IsSpaceChar, show ('"' : Char) ≠ ' ' from by decide,
    show ('"' : Char) ≠ '\t' from by decide, show ('"' : Char) ≠ '\n' from by decide,
    show ('"' : Char) ≠ '\r' from by decide, show ('"' : Char) ≠ ';' from by decide,
    show ('"' : Char) ≠ '(' from by decide, show ('"' : Char) ≠ ')' from by decide,
    or_self, false_and, ↓reduceIte, hsb, hsize, hf, and_self]
  rw [hR k (by omega)]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.QuoteLexFull
