module

public import Silmaril.Formats.Tokenization.Ascii.Defs

@[expose] public section
namespace Silmaril.Proofs.Formats.Tokenization.Ascii
open Silmaril.Formats
open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Ascii

theorem ofUnicode_some (ts : List SimpleLispToken.Tok)
    (h : ∀ t ∈ ts, ∀ c ∈ t.chars, c.toNat < 128) :
    ∃ tokens, ofUnicode? ts = some tokens ∧ tokens.map Token.unicode = ts := by
  induction ts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    have ht := h t (by simp)
    obtain ⟨rest, hr, he⟩ := ih (fun t hm => h t (by simp [hm]))
    have ht' : Token.ofUnicode? t = some ⟨t, ht⟩ := dite_eq_left ht
    exact ⟨⟨t, ht⟩ :: rest, by rw [ofUnicode?, ht']; simp [hr], by simp [he]⟩

theorem ofUnicode_sound {ts : List SimpleLispToken.Tok} {tokens : List Token}
    (h : ofUnicode? ts = some tokens) : tokens.map Token.unicode = ts := by
  induction ts generalizing tokens with
  | nil => simp [ofUnicode?] at h; subst tokens; rfl
  | cons t ts ih =>
    cases ht : Token.ofUnicode? t with
    | none => simp [ofUnicode?, ht] at h
    | some a =>
      have ha : a.unicode = t := by
        unfold Token.ofUnicode? at ht
        split at ht
        · cases ht; rfl
        · simp at ht
      cases hr : ofUnicode? ts with
      | none => simp [ofUnicode?, ht, hr] at h
      | some rest =>
        have he : a :: rest = tokens := by simpa [ofUnicode?, ht, hr] using h
        rw [← he, List.map_cons, ha, ih hr]

theorem tokenize_some (s : Text) :
    ∃ tokens, tokenize? s = some tokens ∧
      tokens.map Token.unicode = SimpleLispToken.tokenize s.toChars := by
  apply ofUnicode_some
  intro t ht c hc
  apply s.chars_ascii c
  rw [← SimpleLispToken.detokenize_tokenize s.toChars]
  exact List.mem_flatten.mpr ⟨t.chars, List.mem_map.mpr ⟨t, ht, rfl⟩, hc⟩

theorem encode_eq (tokens : List Token) :
    encodeList Token.encode tokens =
      (SimpleLispToken.detokenize (tokens.map Token.unicode)).map Silmaril.Ascii.toByte := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
    simp only [encodeList, List.flatMap_cons, SimpleLispToken.detokenize,
      List.map_cons, List.flatten_cons, List.map_append] at *
    rw [ih]
    rfl

theorem token_utf8 (t : Token) : Utf8.encode t.unicode.chars = t.encode := by
  let text : Formats.Ascii.Checked.Text := ⟨String.ofList t.unicode.chars, by
    simpa [Silmaril.Ascii.isAsciiStr, Silmaril.Ascii.isAscii] using t.ascii⟩
  simpa only [text, Formats.Ascii.Checked.Text.toChars, String.toList_ofList,
    Formats.Ascii.Checked.Text.toBytes, Token.encode] using text.utf8_of_text

theorem commutes_of_checked {s : Text} {tokens : List Token}
    (h : tokenize? s = some tokens) : Commutes s tokens := by
  have hu := ofUnicode_sound h
  have hb : encodeList Token.encode tokens = s.toBytes := by
    rw [encode_eq, hu, SimpleLispToken.detokenize_tokenize]
    rfl
  exact ⟨h, hu, hb, hb.trans s.utf8_of_text.symm⟩

theorem commutes (s : Text) : ∃ tokens, Commutes s tokens := by
  obtain ⟨tokens, hc, _⟩ := tokenize_some s
  exact ⟨tokens, commutes_of_checked hc⟩

/-- An out-of-range byte anywhere in the input prevents successful tokenization. -/
theorem tokenizeBytes_none {bs : Tokenization.Bytes} (h : ∃ b ∈ bs, 128 ≤ b.toNat) :
    tokenizeBytes? bs = none := by
  have hb : Formats.Ascii.Checked.Text.ofBytes? bs = none := by
    rw [← Option.not_isSome_iff_eq_none, Formats.Ascii.Checked.Text.ofBytes?_isSome_iff]
    intro hgood
    obtain ⟨b, hb, hge⟩ := h
    exact Nat.not_lt.mpr hge (hgood b hb)
  simp only [tokenizeBytes?, hb, Option.bind_none]


end Silmaril.Proofs.Formats.Tokenization.Ascii
end
