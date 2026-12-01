module

public import Silmaril.Formats.Tokenization.Literal.Demo.Defs
public import Silmaril.Formats.Tokenization.BytesLike
public import Silmaril.Prelude.Tokens.KernelLike
public import Silmaril.Formats.Tokenization.Ascii.Defs
import Silmaril.Formats.Tokenization.Literal.Thms
import Silmaril.Formats.Tokenization.Literal.Scanner.Thms
import Silmaril.Formats.Tokenization.Ascii.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal.Demo

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization.Literal.Demo
open Silmaril.Formats.Tokenization.Literal.Scanner
open Silmaril.Formats.Ascii.Checked (Text)

theorem lookup_mapKeys {α β τ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : ∀ ⦃a b⦄, f a = f b → a = b)
    (entries : List (List α × τ)) (key : List α) :
    (SparseTrie.ofEntries (mapKeys f entries)).lookup (key.map f) =
      (SparseTrie.ofEntries entries).lookup key := by
  simp only [SparseTrie.lookup_ofEntries]
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨k, v⟩ := entry
    have he : (key.map f == k.map f) = (key == k) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ e => hf e) h, congrArg (List.map f)⟩
    change (((k.map f, v) :: mapKeys f entries).lookup (key.map f)) =
      ((k, v) :: entries).lookup key
    rw [List.lookup_cons, List.lookup_cons, he, ih]

private theorem toChar_injective :
    ∀ ⦃a b : AsciiChar⦄, a.toChar = b.toChar → a = b := by
  intro a b h
  exact Option.some.inj ((Formats.Ascii.Checked.Char.ofChar?_toChar a).symm.trans
    ((congrArg Formats.Ascii.Checked.Char.ofChar? h).trans
      (Formats.Ascii.Checked.Char.ofChar?_toChar b)))

private theorem map_toChar (text : Text) :
    text.toList.map Formats.Ascii.Checked.Char.toChar = text.toChars := by
  rw [← Text.toChars_ofList, Text.ofList_toList]

theorem lookup_unicodeTrie {τ : Type} (entries : List (List AsciiChar × τ)) (text : Text) :
    (unicodeTrie entries).lookup text.toString = (SparseTrie.ofEntries entries).lookup text.toList := by
  change (SparseTrie.ofEntries (mapKeys Formats.Ascii.Checked.Char.toChar entries)).lookup
    text.toChars = _
  rw [← map_toChar, lookup_mapKeys _ toChar_injective]

theorem scanAscii_toUnicode {τ : Type} (entries : List (List AsciiChar × τ)) (text : Text) :
    (scanAscii entries text).map (Token.map (List.map Formats.Ascii.Checked.Char.toChar) id) =
      scanString (unicodeTrie entries) text.toString := by
  simpa only [scanAscii, scanString, scanChars, map_toChar, Text.toChars, Text.toString, unicodeTrie] using
    (scanBy_map (classify ∘ Formats.Ascii.Checked.Char.toChar) classify
      (SparseTrie.ofEntries entries).lookup
      (SparseTrie.ofEntries (mapKeys Formats.Ascii.Checked.Char.toChar entries)).lookup
      Formats.Ascii.Checked.Char.toChar id (fun _ => rfl) (fun k => by
        rw [lookup_mapKeys Formats.Ascii.Checked.Char.toChar toChar_injective entries k,
          Option.map_id, id_eq]) text.toList).symm

theorem byteTokens_lossless {τ : Type} (t : CharTrie τ) (text : Text) :
    (byteTokens t text).toList.flatMap Token.lexeme = text.toBytes := by
  have h := scanBytes_lower t text.toString
  rw [show utf8 text.toString = text.toBytes from text.utf8_toString] at h
  simpa only [byteTokens, KTokens.toList_ofList] using scanBytes_lossless _ _ _ h

theorem byteTokens_denote {τ : Type} (t : CharTrie τ) (text : Text) :
    (toBytesLike (graph (Token.lexeme (α := UInt8) (τ := τ)))).denote
      (byteTokens t text) text.toBytes := by
  change lift (graph Token.lexeme) (byteTokens t text).toList text.toBytes
  rw [lift_graph]
  exact (byteTokens_lossless t text).symm

theorem byteTokens_consume {τ : Type} (t : CharTrie τ) (text : Text) (rest : Bytes) :
    consumeList (fun token : Token UInt8 τ => consumeLiteral token.lexeme)
      (byteTokens t text).toList (text.toBytes ++ rest) = some rest := by
  rw [consumeList_literals, consumeLiteral_eq_some]
  change text.toBytes ++ rest = (byteTokens t text).toList.flatMap Token.lexeme ++ rest
  rw [byteTokens_lossless]

theorem asciiTriangle_sharedBytes {τ : Type} (t : CharTrie τ) (text : Text)
    {tokens : List Ascii.Token} (h : Ascii.Commutes text tokens) :
    (byteTokens t text).toList.flatMap Token.lexeme = encodeList Ascii.Token.encode tokens := by
  rw [byteTokens_lossless, h.bytes]

end Silmaril.Proofs.Formats.Tokenization.Literal.Demo
