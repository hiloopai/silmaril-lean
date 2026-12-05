module

public import Silmaril.Formats.Tokenization.BPE.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Defs

/-! # Typed ordinary rank BPE

The rank is the original ordinary catalog ID. The bound makes its projection to
`UInt32` exact, including the sentinel ID. The caller supplies a single byte
piece and its source offset. The result retains typed IDs and the original
byte slices.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.BPE

open Vocabulary Literal

structure RankedVocabulary where
  vocab : Compiled
  bounded : (spellingEntries vocab.catalog.rows .ordinary).all
    (fun entry => decide (entry.2 < UInt32.size)) = true

namespace RankedVocabulary

def rankLookup (v : RankedVocabulary) : RankLookup :=
  fun bytes => (v.vocab.lookup? .ordinary bytes).map fun id => id.erase.toUInt32

/-- Take the whole-piece hit first, otherwise use the reference merge loop. -/
def chunks (v : RankedVocabulary) (input : Bytes) : List Bytes :=
  match input with
  | [] => []
  | _ :: _ =>
    if (v.rankLookup input).isSome then [input] else segment v.rankLookup input

/-- The computed chunks must each have an ordinary spelling ID in this catalog. -/
def ValidPiece (v : RankedVocabulary) (input : Bytes) : Prop :=
  ∀ chunk ∈ v.chunks input, ∃ id, v.vocab.lookup? .ordinary chunk = some id

def encodePieces? (v : RankedVocabulary) (input : Bytes) : Option (List (Piece v.vocab.Id)) :=
  (v.chunks input).mapM fun bytes =>
    (v.vocab.lookup? .ordinary bytes).map fun id => ⟨id, bytes⟩

def encodeSpans? (v : RankedVocabulary) (start : Nat) (input : Bytes) :
    Option (List (Scanner.Located UInt8 v.vocab.Id)) :=
  (v.encodePieces? input).map (locate start)

end RankedVocabulary

end Silmaril.Formats.Tokenization.BPE
