module

public import Silmaril.Formats.Tokenization.Literal.Demo.Defs
public import Silmaril.Formats.Tokenization.BytesLike
public import Silmaril.Prelude.Tokens.KernelLike
public import Silmaril.Formats.Tokenization.Literal.Thms
public import Silmaril.Formats.Tokenization.Literal.Scanner.Thms
public import Silmaril.Formats.Tokenization.Ascii.Thms
import Silmaril.Proofs.Formats.Tokenization.Literal.Demo.Transport

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Demo

open Silmaril.Formats.Tokenization.Literal.Scanner
open Silmaril.Formats.Ascii.Checked (Text)

theorem lookup_mapKeys {α β τ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : ∀ ⦃a b⦄, f a = f b → a = b)
    (entries : List (List α × τ)) (key : List α) :
    (SparseTrie.ofEntries (mapKeys f entries)).lookup (key.map f) =
      (SparseTrie.ofEntries entries).lookup key :=
  Proofs.Formats.Tokenization.Literal.Demo.lookup_mapKeys f hf entries key

theorem lookup_unicodeTrie {τ : Type} (entries : List (List AsciiChar × τ)) (text : Text) :
    (unicodeTrie entries).lookup text.toString = (SparseTrie.ofEntries entries).lookup text.toList :=
  Proofs.Formats.Tokenization.Literal.Demo.lookup_unicodeTrie entries text

theorem scanAscii_toUnicode {τ : Type} (entries : List (List AsciiChar × τ)) (text : Text) :
    (scanAscii entries text).map (Token.map (List.map Formats.Ascii.Checked.Char.toChar) id) =
      scanString (unicodeTrie entries) text.toString :=
  Proofs.Formats.Tokenization.Literal.Demo.scanAscii_toUnicode entries text

/-- The independent byte scan agrees on both recognition and exact spelling. -/
theorem scanBytes_of_text {τ : Type} (t : CharTrie τ) (text : Text) :
    scanBytes t.lower text.toBytes = some (byteTokens t text).toList := by
  rw [← text.utf8_toString, byteTokens, KTokens.toList_ofList]
  exact scanBytes_lower t text.toString

theorem byteTokens_lossless {τ : Type} (t : CharTrie τ) (text : Text) :
    (byteTokens t text).toList.flatMap Token.lexeme = text.toBytes :=
  Proofs.Formats.Tokenization.Literal.Demo.byteTokens_lossless t text

theorem byteTokens_denote {τ : Type} (t : CharTrie τ) (text : Text) :
    (toBytesLike (graph (Token.lexeme (α := UInt8) (τ := τ)))).denote
      (byteTokens t text) text.toBytes :=
  Proofs.Formats.Tokenization.Literal.Demo.byteTokens_denote t text

theorem byteTokens_consume {τ : Type} (t : CharTrie τ) (text : Text) (rest : Bytes) :
    consumeList (fun token : Token UInt8 τ => consumeLiteral token.lexeme)
      (byteTokens t text).toList (text.toBytes ++ rest) = some rest :=
  Proofs.Formats.Tokenization.Literal.Demo.byteTokens_consume t text rest

/-- The literal dictionary scanner and the existing ASCII tokenizer triangle
have a common exact byte denotation. Their lexical policies may differ. -/
theorem asciiTriangle_sharedBytes {τ : Type} (t : CharTrie τ) (text : Text)
    {tokens : List Ascii.Token} (h : Ascii.Commutes text tokens) :
    (byteTokens t text).toList.flatMap Token.lexeme = encodeList Ascii.Token.encode tokens :=
  Proofs.Formats.Tokenization.Literal.Demo.asciiTriangle_sharedBytes t text h

theorem foldedLookup_eq {τ : Type} (entries : List (String × τ)) (key : List Char) :
    foldedLookup entries key =
      (mapKeys Char.toLower (entries.map fun (k, v) => (k.toList, v))).lookup
        (key.map Char.toLower) :=
  SparseTrie.lookup_ofEntries _ _

theorem scanFolded_lossless {τ : Type} (entries : List (String × τ)) (input : String) :
    String.ofList ((scanFolded entries input).flatMap Token.lexeme) = input := by
  rw [scanFolded, scanBy_lossless, String.ofList_toList]

end Silmaril.Formats.Tokenization.Literal.Demo

end
