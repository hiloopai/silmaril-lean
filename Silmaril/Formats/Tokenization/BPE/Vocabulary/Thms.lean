module

public import Silmaril.Formats.Tokenization.BPE.Vocabulary.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
import Silmaril.Proofs.Formats.Tokenization.BPE.Vocabulary.Adapter

public section

namespace Silmaril.Formats.Tokenization.BPE.RankedVocabulary

open Vocabulary Literal

variable (v : RankedVocabulary)

/-- Rank lookup round-trips to the original IDs, including lookup misses. -/
theorem rankLookup_toNat (bytes : Bytes) :
    (v.rankLookup bytes).map UInt32.toNat = v.vocab.lookupNat? .ordinary bytes :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.rankLookup_toNat v bytes

/-- The typed result has the reference's minimum-rank and leftmost-tie policy,
including its whole-piece shortcut and final lookup failures. -/
theorem encodePieces_ranks (input : Bytes) :
    (v.encodePieces? input).map (List.map fun p => p.id.erase.toUInt32) =
      encodePiece? v.rankLookup input :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodePieces_ranks v input

/-- Every successful output denotes the piece as nonempty ordinary spellings. -/
theorem encodePieces_parse {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) : v.vocab.Parse pieces input :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodePieces_parse v h

/-- Decoding each returned ID in the ordinary namespace recovers the input bytes. -/
theorem encodePieces_decode {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) :
    (pieces.mapM fun p => v.vocab.decode? .ordinary p.id).map List.flatten = some input :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodePieces_decode v h

/-- Exact success domain for the computed chunks, including the empty piece and
whole-piece hits. Singleton coverage is one sufficient condition. -/
theorem encodePieces_total_iff {input : Bytes} :
    (∃ pieces, v.encodePieces? input = some pieces) ↔ v.ValidPiece input :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodePieces_total_iff v

theorem encodePieces_total {input : Bytes}
    (covered : ∀ byte ∈ input, ∃ id, v.vocab.lookup? .ordinary [byte] = some id) :
    ∃ pieces, v.encodePieces? input = some pieces :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodePieces_total v covered

/-- A successful span observation locates a valid parse. The starts and stops
tile the interval from the supplied offset to the end of the input. For any
reported span, `Compiled.parse_slice` recovers its exact input bytes. -/
theorem encodeSpans_sound {start : Nat} {input : Bytes}
    {spans : List (Scanner.Located UInt8 v.vocab.Id)}
    (h : v.encodeSpans? start input = some spans) :
    (∃ pieces, v.vocab.Parse pieces input ∧ spans = locate start pieces) ∧
      spans.map Scanner.Located.start ++ [start + input.length] =
        start :: spans.map Scanner.Located.stop :=
  Proofs.Formats.Tokenization.BPE.Vocabulary.encodeSpans_sound v h

/-- A map preserving successful ordinary lookups carries a selected BPE result
to a valid tokenization in the loaded vocabulary, with unchanged spans and
lexemes. The premise concerns the lookup graph. The conclusion is relational. -/
theorem encodePieces_lift {loaded : Compiled} (f : v.vocab.Id → loaded.Id)
    (lookup : ∀ ⦃bytes id⦄, v.vocab.lookup? .ordinary bytes = some id →
      loaded.lookup? .ordinary bytes = some (f id))
    {start : Nat} {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) :
    loaded.Parse (pieces.map (Piece.map f)) input ∧
      locate start (pieces.map (Piece.map f)) =
        (locate start pieces).map (fun s => ⟨s.start, s.stop, s.token.map id f⟩) :=
  ⟨Proofs.Formats.Tokenization.BPE.Vocabulary.parse_map_lookup f lookup (v.encodePieces_parse h),
    locate_map f start pieces⟩

/-- Row-preserving inclusion gives the lift with the original natural IDs. -/
theorem encodePieces_lift_included {loaded : Compiled} (includes : v.vocab.Included loaded)
    {start : Nat} {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) :
    loaded.Parse (pieces.map (Piece.map (Compiled.embed includes))) input ∧
      locate start (pieces.map (Piece.map (Compiled.embed includes))) =
        (locate start pieces).map
          (fun s => ⟨s.start, s.stop, s.token.map id (Compiled.embed includes)⟩) :=
  v.encodePieces_lift (Compiled.embed includes) (fun ⦃_ _⦄ hit => Compiled.lookup?_embed includes hit) h

end Silmaril.Formats.Tokenization.BPE.RankedVocabulary
