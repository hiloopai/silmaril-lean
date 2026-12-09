module

public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Parse

public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open Silmaril.Formats.Tokenization.Literal

theorem Compiled.parse_iff {v : Compiled} {pieces : List (Piece v.Id)} {input : Bytes} :
    v.Parse pieces input ↔
      (∀ piece ∈ pieces, piece.bytes ≠ [] ∧ v.family .ordinary piece.id piece.bytes) ∧
      pieces.flatMap Piece.bytes = input :=
  Proofs.Formats.Tokenization.Vocabulary.parse_iff

/-- Rows preserved by inclusion justify the same segmentation of the same input. -/
theorem Compiled.parse_embed {small large : Compiled} (h : small.Included large)
    {pieces : List (Piece small.Id)} {input : Bytes} (parsed : small.Parse pieces input) :
    large.Parse (pieces.map (Piece.map (embed h))) input :=
  Proofs.Formats.Tokenization.Vocabulary.parse_embed h parsed

/-- Mapping IDs in each piece preserves all byte spans and their lexemes. -/
theorem locate_map {Id Next : Type} (f : Id → Next) (start : Nat) (pieces : List (Piece Id)) :
    locate start (pieces.map (Piece.map f)) =
      (locate start pieces).map (fun item => ⟨item.start, item.stop, item.token.map id f⟩) :=
  Proofs.Formats.Tokenization.Vocabulary.locate_map f start pieces

/-- A located piece addresses exactly its spelling in the original input. -/
theorem Compiled.parse_slice {v : Compiled} {pieces : List (Piece v.Id)} {input : Bytes}
    (parsed : v.Parse pieces input) {start : Nat} {item : Scanner.Located UInt8 v.Id}
    (mem : item ∈ locate start pieces) :
    start ≤ item.start ∧ item.stop = item.start + item.token.lexeme.length ∧
      item.stop ≤ start + input.length ∧
      (input.drop (item.start - start)).take (item.stop - item.start) = item.token.lexeme :=
  Proofs.Formats.Tokenization.Vocabulary.parse_slice parsed mem

end Silmaril.Formats.Tokenization.Vocabulary

end
