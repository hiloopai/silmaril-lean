module

import Silmaril.Formats.Tokenization.BPE.Vocabulary.Thms
import all Silmaril.Formats.Tokenization.BPE.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms
import all Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary.Defs

/-! # Piece observations on the audited cl100k slice and a competing pair -/

namespace Silmaril.Formats.Tokenization.BPE.VocabularyExamples

open Vocabulary Literal
open Vocabulary.Tiktoken

private def shard : RankedVocabulary := ⟨Cl100k.Ordinary.vocab, by decide⟩
private def he : Bytes := [0x68, 0x65]
private def tailByte : Bytes := [0xac]
private def input : Bytes := he ++ tailByte

private def shardHe : shard.vocab.Id := (shard.vocab.create? 383).get (by decide)
private def shardTail : shard.vocab.Id := (shard.vocab.create? 105).get (by decide)
private def shardPieces : List (Piece shard.vocab.Id) := [⟨shardHe, he⟩, ⟨shardTail, tailByte⟩]

-- The pair for `he` can merge even though the fixture has no ID for `e`.
theorem shardMissingSingleton : shard.vocab.lookupNat? .ordinary [0x65] = none := by decide

theorem shardEncodes : shard.encodePieces? input = some shardPieces := by decide_cbv

theorem shardSpans :
    shard.encodeSpans? 9 input =
      some [⟨9, 11, ⟨he, .matched shardHe⟩⟩, ⟨11, 12, ⟨tailByte, .matched shardTail⟩⟩] := by
  rw [RankedVocabulary.encodeSpans?, shardEncodes]
  rfl

private def originalIdPieces : List (Piece cl100kParent.Id) :=
  shardPieces.map (Piece.map (Compiled.embed cl100kOrdinary_included))

theorem shardLifts : cl100kParent.Parse originalIdPieces input ∧
    locate 9 originalIdPieces =
      (locate 9 shardPieces).map
        (fun s => ⟨s.start, s.stop, s.token.map id (Compiled.embed cl100kOrdinary_included)⟩) :=
  shard.encodePieces_lift_included cl100kOrdinary_included shardEncodes

theorem shardLiftIds : originalIdPieces.map (fun p => p.id.erase) = [383, 105] := by decide

-- This local subset gives `he` and `ac` fresh IDs in the opposite rank order.
private def localSubset : RankedVocabulary :=
  ⟨(Compiled.ofRows? [(0, .spelled .ordinary he), (1, .spelled .ordinary tailByte)]).get
    (by decide), by decide⟩

private def localHe : localSubset.vocab.Id := (localSubset.vocab.create? 0).get (by decide)

private def localTail : localSubset.vocab.Id := (localSubset.vocab.create? 1).get (by decide)
private def localPieces : List (Piece localSubset.vocab.Id) := [⟨localHe, he⟩, ⟨localTail, tailByte⟩]

private def toShard (id : localSubset.vocab.Id) : shard.vocab.Id :=
  if id.erase = 0 then shardHe else shardTail

private theorem toShard_lookup {bytes : Bytes} {id : localSubset.vocab.Id}
    (hit : localSubset.vocab.lookup? .ordinary bytes = some id) :
    shard.vocab.lookup? .ordinary bytes = some (toShard id) := by
  have erased : localSubset.vocab.lookupNat? .ordinary bytes = some id.erase := by
    simp [Compiled.lookupNat?, hit]
  have row := Compiled.lookupNat?_rows_iff.mp erased
  change (id.erase, Row.spelled .ordinary bytes) ∈
    [(0, Row.spelled .ordinary he), (1, Row.spelled .ordinary tailByte)] at row
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Row.spelled.injEq,
    true_and] at row
  rcases row with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [toShard, ite_eq_left h]
    decide
  · rw [toShard, ite_eq_right (by simp [h])]
    decide

theorem localEncodes : localSubset.encodePieces? input = some localPieces := by decide_cbv

theorem mappedPieces :
    shard.vocab.Parse (localPieces.map (Piece.map toShard)) input ∧
      locate 9 (localPieces.map (Piece.map toShard)) =
        [⟨9, 11, ⟨he, .matched shardHe⟩⟩, ⟨11, 12, ⟨tailByte, .matched shardTail⟩⟩] := by
  exact ⟨(localSubset.encodePieces_lift toShard (fun ⦃_ _⦄ hit => toShard_lookup hit)
    (start := 9) localEncodes).1, by decide⟩

theorem shardUnknownByte : shard.encodeSpans? 9 [0xff] = none := by decide_cbv

-- The same competing-pair construction as in BPE.Examples, with typed catalogs.
private def baseRows : List (Nat × Row) :=
  [(10, .spelled .ordinary [0x61]), (11, .spelled .ordinary [0x62]),
   (12, .spelled .ordinary [0x63]), (5, .spelled .ordinary [0x61, 0x62])]

private def base : RankedVocabulary :=
  ⟨(Compiled.ofRows? baseRows).get (by decide), by decide⟩

private def competing : RankedVocabulary :=
  ⟨(Compiled.ofRows? ((4, .spelled .ordinary [0x62, 0x63]) :: baseRows)).get (by decide), by decide⟩

private theorem baseIncluded : base.vocab.Included competing.vocab := by
  intro n row hit
  apply Catalog.row?_eq_some_iff.mpr
  exact List.mem_cons_of_mem _ (Catalog.row?_eq_some_iff.mp hit)

private def erasedIds (v : RankedVocabulary) (bytes : Bytes) : Option (List Nat) :=
  (v.encodePieces? bytes).map (List.map fun p => p.id.erase)

/-- A new, lower-ranked adjacent pair changes the deterministic output even
with the original rows and IDs preserved and the same singleton coverage. -/
theorem rankedInclusionCounterexample :
    base.vocab.Included competing.vocab ∧
      erasedIds base [0x61, 0x62, 0x63] = some [5, 12] ∧
      erasedIds competing [0x61, 0x62, 0x63] = some [10, 4] :=
  ⟨baseIncluded, by decide_cbv, by decide_cbv⟩

end Silmaril.Formats.Tokenization.BPE.VocabularyExamples
