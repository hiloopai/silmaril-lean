module

public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import all Silmaril.Formats.Tokenization.Literal.Scanner.Defs
import Silmaril.Formats.Tokenization.Literal.Thms
import Silmaril.Proofs.Formats.Tokenization.Literal.Scanner.Core
import Init.Data.ByteArray.Lemmas
import Init.Data.List.TakeDrop

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal.Scanner

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization.Literal.Scanner

universe v

variable {τ : Type v}

theorem scanChars_extension {t u : CharTrie τ} (input : List Char)
    (includes : (SparseTrie.lookup t).Included (SparseTrie.lookup u))
    (misses : ∀ k ∈ charQueries t input,
      SparseTrie.lookup t k = none → SparseTrie.lookup u k = none) :
    scanChars t input = scanChars u input := by
  apply scanBy_agree classify input
  intro k hk
  cases ht : SparseTrie.lookup t k with
  | none => exact (misses k hk ht).symm
  | some v => exact (includes k v ht).symm

theorem scanChars_restrict (t : CharTrie τ) (input : List Char) :
    scanChars (restrictChars t input) input = scanChars t input := by
  symm
  apply scanBy_agree classify input
  intro k hk
  simp only [restrictChars, SparseTrie.lookup_filter]
  cases ht : SparseTrie.lookup t k with
  | none => rfl
  | some v =>
    have hm := queried_hit_is_matched classify (SparseTrie.lookup t) input hk ht
    simp [Option.filter, show k ∈ matchedKeys (scanChars t input) from hm]

theorem restrictChars_least {t u : CharTrie τ} (input : List Char)
    (h : scanChars t input = scanChars u input) :
    (SparseTrie.lookup (restrictChars t input)).Included (SparseTrie.lookup u) := by
  intro k v hk
  rw [restrictChars, SparseTrie.lookup_filter] at hk
  cases ht : SparseTrie.lookup t k with
  | none => simp [ht] at hk
  | some value =>
    have hs : k ∈ matchedKeys (scanChars t input) ∧ value = v := by
      simpa [ht, Option.filter] using hk
    have hm := hs.1
    rw [matchedKeys, List.mem_filterMap] at hm
    obtain ⟨tok, htok, hkey⟩ := hm
    rcases tok with ⟨lexeme, kind⟩
    cases kind with
    | unknown => simp at hkey
    | whitespace => simp at hkey
    | matched payload =>
      simp only [Option.some.injEq] at hkey
      subst lexeme
      have hp := matched_lookup classify (SparseTrie.lookup t) input htok
      have hv : payload = v := (Option.some.inj (hp.symm.trans ht)).trans hs.2
      subst payload
      rw [h] at htok
      exact matched_lookup classify (SparseTrie.lookup u) input htok

theorem scanChars_erase (t : CharTrie τ) (input : List Char) :
    scanChars t.erase input = (scanChars t input).map (Token.map id (fun _ => ())) := by
  simpa [scanChars] using scanBy_map classify classify (SparseTrie.lookup t)
    (SparseTrie.lookup t.erase) id (fun _ => ()) (fun _ => rfl)
    (fun k => by simp [SparseTrie.lookup_erase]) input

private theorem utf8_ofList (cs : List Char) :
    utf8 (String.ofList cs) = cs.flatMap String.utf8EncodeChar := by
  simp [utf8, String.toUTF8_eq_toByteArray, List.utf8Encode_eq_toByteArray]

private theorem byteCells_encoded (cs : List Char) :
    byteCells cs (cs.flatMap String.utf8EncodeChar) =
      cs.map (fun c => (c, String.utf8EncodeChar c)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, byteCells, ← String.length_utf8EncodeChar,
      List.take_append_length, List.drop_append_length, ih]
    rfl

private theorem cellBytes_encoded (cs : List Char) :
    cellBytes (cs.map fun c => (c, String.utf8EncodeChar c)) = utf8 (String.ofList cs) := by
  simp [cellBytes, List.flatMap_map, utf8_ofList]

private theorem scanBytes_encoded (t : ByteTrie τ) (s : String) :
    scanBytes t (utf8 s) = some
      ((scanBy classify (fun key => t.lookup (utf8 (String.ofList key))) s.toList).map
        Token.toUtf8) := by
  simp only [scanBytes, decode_utf8_iff.mpr (rfl : utf8 s = utf8 s)]
  have hbytes : utf8 s = s.toList.flatMap String.utf8EncodeChar := by
    simpa using utf8_ofList s.toList
  rw [hbytes, byteCells_encoded]
  rw [scanBy_map classify (fun cell => classify cell.1)
    (fun key => t.lookup (utf8 (String.ofList key))) _
    (fun c => (c, String.utf8EncodeChar c)) id (fun _ => rfl)
    (fun k => by simp [cellBytes_encoded])]
  have hkind (k : Kind τ) : (k.map id).map id = k.map id := by cases k <;> rfl
  simp only [List.map_map, Function.comp_def, Token.map, cellBytes_encoded, hkind]
  rfl

theorem scanBytes_lower (t : CharTrie τ) (s : String) :
    scanBytes t.lower (utf8 s) = some ((scanString t s).map Token.toUtf8) := by
  have h : (fun key => t.lower.lookup (utf8 (String.ofList key))) = SparseTrie.lookup t := by
    funext key
    simp [CharTrie.lookup_lower_utf8, CharTrie.lookup]
  rw [scanBytes_encoded, h, scanString, scanChars]

private theorem flatten_toUtf8 (tokens : List (Token Char τ)) :
    (tokens.map Token.toUtf8).flatMap Token.lexeme =
      (tokens.flatMap Token.lexeme).flatMap String.utf8EncodeChar := by
  induction tokens with
  | nil => rfl
  | cons token tokens ih =>
    simp [Token.toUtf8, Token.map, utf8_ofList, List.flatMap_append, ih]

theorem scanBytes_lossless (t : ByteTrie τ) (bs : Bytes) (tokens : List (Token UInt8 τ))
    (h : scanBytes t bs = some tokens) : tokens.flatMap Token.lexeme = bs := by
  cases hd : String.fromUTF8? bs.toByteArray with
  | none => simp [scanBytes, hd] at h
  | some s =>
    rw [← decode_utf8_iff.mp hd, scanBytes_encoded] at h
    rw [← Option.some.inj h, flatten_toUtf8, scanBy_lossless, ← utf8_ofList]
    simpa using decode_utf8_iff.mp hd

theorem scanBytes_nonempty (t : ByteTrie τ) (bs : Bytes) (tokens : List (Token UInt8 τ))
    (h : scanBytes t bs = some tokens) (token : Token UInt8 τ) (hm : token ∈ tokens) :
    token.lexeme ≠ [] := by
  cases hd : String.fromUTF8? bs.toByteArray with
  | none => simp [scanBytes, hd] at h
  | some s =>
    rw [← decode_utf8_iff.mp hd, scanBytes_encoded] at h
    rw [← Option.some.inj h, List.mem_map] at hm
    obtain ⟨ct, hct, rfl⟩ := hm
    have hn := scanBy_nonempty _ _ _ _ hct
    cases he : ct.lexeme with
    | nil => exact (hn he).elim
    | cons c cs =>
      simp only [Token.toUtf8, Token.map, utf8_ofList, he, List.flatMap_cons]
      exact fun hnil => String.utf8EncodeChar_ne_nil (List.append_eq_nil_iff.mp hnil).1

theorem scanBytes_invalid (t : ByteTrie τ) (bs : Bytes) :
    scanBytes t bs = none ↔ String.fromUTF8? bs.toByteArray = none := by
  cases h : String.fromUTF8? bs.toByteArray <;> simp [scanBytes, h]

theorem scanBytes_agree {t u : ByteTrie τ} (bs : Bytes)
    (h : ∀ keys, byteQueries t bs = some keys → ∀ k ∈ keys, t.lookup k = u.lookup k) :
    scanBytes t bs = scanBytes u bs := by
  cases hd : String.fromUTF8? bs.toByteArray with
  | none => simp [scanBytes, hd]
  | some s =>
    simp only [scanBytes, hd]
    congr 2
    apply scanBy_agree
    intro k hk
    exact h _ (by simp [byteQueries, hd]) (cellBytes k) (List.mem_map_of_mem hk)

end Silmaril.Proofs.Formats.Tokenization.Literal.Scanner
