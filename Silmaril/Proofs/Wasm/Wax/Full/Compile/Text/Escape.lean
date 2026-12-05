module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs

public section

/-! # Proofs: WAT strings and identifiers read back

The readers of `Text.Escape.Defs` invert the renderer's spellings. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape

open Silmaril.Wasm.Wax.Full.Text

theorem consBytes_consBytes (a b : List UInt8) (o : Option (List UInt8 × List Char)) :
    consBytes a (consBytes b o) = consBytes (a ++ b) o := by
  cases o with
  | none => rfl
  | some p => obtain ⟨x, y⟩ := p; simp [consBytes]

/-- The facts about one hexadecimal digit that reading an escape needs. -/
theorem hexDigit_facts : ∀ n, n < 16 →
    hexDigit n ≠ 't' ∧ hexDigit n ≠ 'n' ∧ hexDigit n ≠ 'r' ∧ hexDigit n ≠ '"' ∧
    hexDigit n ≠ '\'' ∧ hexDigit n ≠ '\\' ∧ hexVal? (hexDigit n) = some n := by
  decide

theorem read_hexByte (x : UInt8) (r : List Char) :
    readStringBody (hexByte x ++ r) = consBytes [x] (readStringBody r) := by
  have h1 : x.toNat / 16 < 16 := by have := x.toNat_lt; omega
  have h2 : x.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hexDigit_facts _ h1
  have b7 := (hexDigit_facts _ h2).2.2.2.2.2.2
  have hx : (x.toNat / 16 * 16 + x.toNat % 16).toUInt8 = x := by
    have : x.toNat / 16 * 16 + x.toNat % 16 = x.toNat := by omega
    rw [this]; simp
  simp only [hexByte, List.cons_append, List.nil_append]
  rw [readStringBody.eq_def]
  simp [a1, a2, a3, a4, a5, a6, a7, b7, hx]

theorem read_escChar (c : Char) (h : needsHex c = false) (r : List Char) :
    readStringBody (escChar c ++ r) = consBytes (String.utf8EncodeChar c) (readStringBody r) := by
  unfold escChar
  by_cases ht : c = '\t'
  · subst ht; rw [readStringBody.eq_def]; simp; rfl
  by_cases hn : c = '\n'
  · subst hn; rw [readStringBody.eq_def]; simp; rfl
  by_cases hr : c = '\r'
  · subst hr; rw [readStringBody.eq_def]; simp; rfl
  by_cases hq : c = '"'
  · subst hq; rw [readStringBody.eq_def]; simp; rfl
  by_cases hb : c = '\\'
  · subst hb; rw [readStringBody.eq_def]; simp; rfl
  have hlo : ¬ c.toNat < 32 := by
    intro hlt
    simp [needsHex, hlt, ht, hn, hr] at h
  have h127 : c.toNat ≠ 127 := by
    intro he
    simp [needsHex, he] at h
  rw [readStringBody.eq_def]
  simp [ht, hn, hr, hq, hb, hlo, h127]

theorem read_hexBytes (l : List UInt8) (r : List Char) :
    readStringBody (l.flatMap hexByte ++ r) = consBytes l (readStringBody r) := by
  induction l with
  | nil => cases h : readStringBody r <;> simp [consBytes, h]
  | cons x l ih =>
    rw [List.flatMap_cons, List.append_assoc, read_hexByte, ih, consBytes_consBytes]
    rfl

theorem read_escChars (l : List Char) (h : l.any needsHex = false) (r : List Char) :
    readStringBody (l.flatMap escChar ++ r) =
      consBytes (l.flatMap String.utf8EncodeChar) (readStringBody r) := by
  induction l with
  | nil => cases h' : readStringBody r <;> simp [consBytes, h']
  | cons c l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, List.append_assoc, read_escChar c h.1, ih h.2, consBytes_consBytes,
      List.flatMap_cons]

/-- Reading back a rendered string body gives the original bytes, and stops exactly
at the closing quote. -/
theorem readStringBody_escapeChars (b : ByteArray) (rest : List Char) :
    readStringBody (escapeChars b ++ '"' :: rest) = some (b.data.toList, rest) := by
  have hq : readStringBody ('"' :: rest) = some ([], rest) := by
    rw [readStringBody.eq_def]; simp
  unfold escapeChars
  split
  · next cs hcs =>
    split
    · rw [read_hexBytes, hq]; simp [consBytes]
    · next hany =>
      rw [read_escChars _ (by simpa using hany), hq]
      have hsome : b.utf8Decode?.isSome := by simp [hcs]
      have henc := ByteArray.utf8Encode_get_utf8Decode? (b := b) (h := hsome)
      simp only [hcs, Option.get_some] at henc
      have : cs.toList.flatMap String.utf8EncodeChar = b.data.toList := by
        rw [← henc]; rfl
      simp [consBytes, this]
  · rw [read_hexBytes, hq]; simp [consBytes]

theorem takeWhile_dropWhile_idChars (l rest : List Char) (hl : l.all isIdChar = true)
    (hr : ∀ c ∈ rest.head?, isIdChar c = false) :
    (l ++ rest).takeWhile isIdChar = l ∧ (l ++ rest).dropWhile isIdChar = rest := by
  induction l with
  | nil =>
    cases rest with
    | nil => simp
    | cons c r =>
      have : isIdChar c = false := hr c (by simp)
      simp [this]
  | cons c l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp [hl.1, ih hl.2]

theorem fromUTF8?_toUTF8 (x : String) :
    String.fromUTF8? ⟨x.toUTF8.data.toList.toArray⟩ = some x := by
  show String.fromUTF8? x.toByteArray = some x
  unfold String.fromUTF8?
  exact dite_eq_left_of_eq_true (eq_true x.isValidUTF8) ▸ rfl

/-- Reading back a rendered identifier gives the identifier, and stops where it
ends, provided the next character cannot continue a plain `$id`. -/
theorem readId_idSpelling (x : String) (rest : List Char)
    (hr : ∀ c ∈ rest.head?, isIdChar c = false) :
    readId ((idSpelling x).toList ++ rest) = some (x, rest) := by
  unfold idSpelling
  split
  · next hv =>
    simp only [isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at hv
    obtain ⟨hne, hall⟩ := hv
    obtain ⟨c, cs, hx⟩ := List.exists_cons_of_ne_nil hne
    have hc : isIdChar c = true := hall c (by simp [hx])
    have hcq : c ≠ '"' := by intro h; subst h; simp [isIdChar] at hc
    have ⟨ht, hd⟩ := takeWhile_dropWhile_idChars x.toList rest (List.all_eq_true.2 hall) hr
    have hl : ("$" ++ x).toList = '$' :: x.toList := by simp [String.toList_append]
    rw [hl, List.cons_append]
    simp only [readId]
    rw [hx] at ht hd ⊢
    rw [List.cons_append] at ht hd ⊢
    have hxs : String.ofList (c :: cs) = x := by rw [← hx]; simp
    simp [hcq, ht, hd, hxs]
  · have := fromUTF8?_toUTF8 x
    simp only [quote, quoteBytes, String.toList_append, String.toList_ofList]
    simp only [readId, List.cons_append, List.nil_append, List.append_assoc]
    have hd : "$".toList = ['$'] := rfl
    rw [hd, List.cons_append, List.nil_append]
    simp only [List.head?_cons, List.tail_cons, ite_true]
    rw [readStringBody_escapeChars]
    show (String.fromUTF8? { data := x.toUTF8.data.toList.toArray }).bind
      (fun s => some (s, rest)) = some (x, rest)
    rw [this]; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Escape
