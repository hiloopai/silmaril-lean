module

public import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
public import Silmaril.Formats.Grammar.C.Word.Thms
public import Silmaril.Formats.Grammar.Prefix.Thms
public import Silmaril.Formats.JsonNumbers.Binary64.Thms
public import Silmaril.Formats.JsonNumbers.Token.Thms
public import Silmaril.Formats.Tokenization.Literal.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms

/-! Checked examples for the public imports in `docs/formats/parsing-index.md`. -/

namespace Silmaril.Formats.ParsingIndex

section LiteralTrie
open Tokenization.Literal

-- A complete UTF-8 key gives the same result in both byte trie representations.
example {α : Type} (trie : CharTrie α) (key : String) :
    trie.lower.toFunctional.lookup (utf8 key) = trie.lookup key := by
  rw [ByteTrie.lookup_toFunctional, CharTrie.lookup_lower_utf8]

end LiteralTrie

section Vocabulary
open Tokenization.Vocabulary

-- Row inclusion preserves a successful qualified lookup through Nat and back.
example {small large : Compiled} (included : small.Included large)
    {kind : Kind} {bytes : Tokenization.Bytes} {token : small.Id}
    (hit : small.lookup? kind bytes = some token) :
    (large.lookupNat? kind bytes).bind large.create? = some (Compiled.embed included token) ∧
      large.decodeNat? kind token.erase = some bytes := by
  refine ⟨(Compiled.lookupNat?_create? large kind bytes).trans
    (Compiled.lookup?_embed included hit), ?_⟩
  rw [← Compiled.erase_embed included token, Compiled.decodeNat?_erase,
    Compiled.decode?_embed included]
  exact Compiled.lookup?_eq_some_iff.mp hit

-- Locate in the smaller vocabulary, then read the same slice after embedding.
example {small large : Compiled} (included : small.Included large)
    {pieces : List (Piece small.Id)} {input : Tokenization.Bytes}
    (parsed : small.Parse pieces input)
    {start : Nat} {item : Tokenization.Literal.Scanner.Located UInt8 small.Id}
    (mem : item ∈ locate start pieces) :
    let embedded : Tokenization.Literal.Scanner.Located UInt8 large.Id :=
      ⟨item.start, item.stop, item.token.map id (Compiled.embed included)⟩
    embedded ∈ locate start (pieces.map (Piece.map (Compiled.embed included))) ∧
      (input.drop (embedded.start - start)).take (embedded.stop - embedded.start) =
        item.token.lexeme := by
  intro embedded
  have mapped : embedded ∈ locate start (pieces.map (Piece.map (Compiled.embed included))) := by
    rw [locate_map]
    exact List.mem_map.mpr ⟨item, mem, rfl⟩
  exact ⟨mapped, (Compiled.parse_slice (Compiled.parse_embed included parsed) mapped).2.2.2⟩

-- Lookup followed by decoding commutes with renumbering even on a miss.
example (v : Compiled) (kind : Kind) (bytes : Tokenization.Bytes) :
    (v.densify.lookupNat? kind bytes).bind (v.densify.decodeNat? kind) =
      (v.lookupNat? kind bytes).bind (v.decodeNat? kind) := by
  rw [Compiled.lookupNat?_densify, Option.bind_assoc]
  exact congrArg ((v.lookupNat? kind bytes).bind)
    (funext (v.decodeNat?_toDenseNat? kind))

-- Meeting restrictions is equivalent to agreement on one common witness.
example {ambient : Catalog} (left right : Restriction ambient) (input : Tokenization.Bytes) :
    (∃ pieces, (left ⊓ right).Parse pieces input) ↔
      ∃ pieces, left.Parse pieces input ∧ right.Parse pieces input :=
  exists_congr fun _ => Restriction.parse_inf_iff

end Vocabulary

section OrderedPrefix
open Grammar.Prefix

-- The left literal fails. The observation on the original input witnesses
-- the relational ordered choice and the split before the final byte.
example :
    Spec.orElse (Spec.literal [0x3a]) (Spec.literal [0x3d, 0x3e])
        [0x3d, 0x3e, 0x30] [0x3d, 0x3e] [0x30] ∧
      ∃ consumed : Tokenization.Bytes, [0x3d, 0x3e, 0x30] = consumed ++ [0x30] ∧
        2 = consumed.length :=
  (observe_iff (orElse_models (q := fun () => literal [0x3d, 0x3e])
    (literal_models [0x3a]) (literal_models [0x3d, 0x3e]))
    [0x3d, 0x3e, 0x30] ⟨[0x3d, 0x3e], 2, [0x30]⟩).mp (by decide +kernel)

end OrderedPrefix

section AsciiClass
open Grammar.Alphabet

-- The nonempty regex match ends where the greedy byte parser stops.
example (cls : AsciiClass) {input word rest : Tokenization.Bytes}
    (parsed : cls.oneOrMoreBytes input = some (word, rest)) :
    input = word ++ rest ∧ word ∈ cls.byteRegex.oneOrMore.eval Empty.elim ∧
      cls.Stops rest ∧ rest.length < input.length := by
  obtain ⟨split, accepted, stops⟩ := AsciiClass.oneOrMoreBytes_eq_some_iff.mp parsed
  exact ⟨split, accepted, stops, AsciiClass.oneOrMoreBytes_progress parsed⟩

end AsciiClass

section CWord
open Grammar.C Grammar.C.Word Grammar.Alphabet

-- At the caller's token boundary, the result records the source split and uses
-- the full spelling for keyword classification in the selected edition.
example (edition : Edition) {input : Tokenization.Bytes} {result : Grammar.Prefix.Observation Token}
    (observed : observe edition input = some result) :
    input = result.value.spelling ++ result.rest ∧
      IsSpelling result.value.spelling ∧ (cIdentifierContinue none true).Stops result.rest ∧
      result.stop = result.value.spelling.length ∧
      (result.value.kind = .keyword ↔ IsKeyword edition result.value.spelling) := by
  obtain ⟨⟨split, spelling, stops, keyword⟩, stop⟩ := (observe_iff edition input result).mp observed
  exact ⟨split, spelling, stops, stop, keyword⟩

end CWord

section JsonNumber
open JsonNumbers
open Silmaril.Numeric.Ieee754.RationalRounding (roundSigned)

-- Lexer acceptance gives a source-preserving CST and a binary64 result
-- determined by the exact byte denotation and lexical sign.
example (chars : List Char) (accepted : (JsonWire.Internal.decimal? .rfc8259 chars).isSome) :
    ∃ token : Token, Token.parse? (Utf8.encode chars) = some token ∧
      token.render = Utf8.encode chars ∧ token.denote = value (Utf8.encode chars) ∧
      parseBinary64? (Utf8.encode chars) =
        some (roundSigned ((Utf8.encode chars).head? == some 0x2D) |value (Utf8.encode chars)|) := by
  have parsed := Token.parse_isSome_iff_decimal.mpr accepted
  obtain ⟨token, hit⟩ := Option.isSome_iff_exists.mp parsed
  exact ⟨token, hit, Token.render_parse hit, Token.denote_parse hit,
    parseBinary64?_of_mem_rfc (Token.parse_isSome_iff.mp parsed)⟩

end JsonNumber

end Silmaril.Formats.ParsingIndex
