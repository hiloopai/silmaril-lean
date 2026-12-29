module

public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Thms
public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms

/-!
# Cookbook Recipe 4: Typed Byte-Trie Vocabularies, Audited Tiktoken Subsets, and Sparse vs. Dense IDs

Demonstrates:
1. Audited finite slices of tiktoken 0.12.0 (`cl100kParent`, `cl100kRestriction`, `o200kParent`)
   with namespace-qualified exact lookup (`.ordinary` vs. `.special`) and typed/Nat ID round-trips.
2. Explicit sparse vs. dense IDs via `Compiled.densify`, `toDense` / `fromDense`, and why
   densification is a renumbering rather than a row-preserving `Included` map.
3. Relational byte segmentation (`Compiled.Parse`) and source byte-span preservation
   (`locate`, `parse_slice`), explicitly witnessing two distinct valid parses of `"€"` in
   `cl100kParent` to emphasize that this is **not** full tiktoken BPE equivalence.
4. Negative regressions: namespace misses, missing keys, absent IDs, out-of-bounds dense indices,
   and invalid catalog construction.

Run:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.TiktokenVocabulary
```
-/

namespace Silmaril.Formats.Cookbook.TiktokenVocabulary

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.Literal (utf8)
open Silmaril.Formats.Tokenization.Vocabulary
  (Catalog Compiled Kind Piece Row locate locate_map)
open Silmaril.Formats.Tokenization.Vocabulary.Tiktoken
  (cl100kParent cl100kRestriction cl100kRestriction_included o200kParent)

private def euroLead : Bytes := [0xE2, 0x82]
private def euroTail : Bytes := [0xAC]
private def euro : Bytes := utf8 "€"

/-! ## 1. Namespace-qualified lookup and typed/Nat ID round-trips on tiktoken slices -/

-- Positive: exact full-key lookup separates `.ordinary` and `.special` namespaces
-- and keeps the original upstream tiktoken sparse IDs.
example :
    cl100kParent.lookupNat? .ordinary (utf8 "h") = some 71 ∧
    cl100kParent.lookupNat? .ordinary (utf8 "he") = some 383 ∧
    o200kParent.lookupNat? .ordinary (utf8 "he") = some 273 ∧
    cl100kParent.lookupNat? .special (utf8 "<|endoftext|>") = some 100257 ∧
    o200kParent.lookupNat? .special (utf8 "<|endoftext|>") = some 199999 := by decide

-- Typed IDs agree with Nat lookup followed by `create?`, and with `ByteArray` via `lookupBytesLike?`.
private def cl100kHeId : cl100kParent.Id := (cl100kParent.create? 383).get (by decide)

example :
    cl100kParent.lookup? .ordinary (utf8 "he") = some cl100kHeId ∧
    cl100kParent.lookupBytesLike? .ordinary (utf8 "he").toByteArray = some cl100kHeId ∧
    (cl100kParent.lookupNat? .ordinary (utf8 "he")).bind cl100kParent.create? = some cl100kHeId ∧
    cl100kParent.decode? .ordinary cl100kHeId = some (utf8 "he") ∧
    cl100kParent.decodeNat? .ordinary cl100kHeId.erase = some (utf8 "he") := by decide

/-! ## 2. Explicit sparse vs. dense IDs -/

private def cl100kDense : Compiled := cl100kParent.densify

-- `cl100kParent` has 7 rows with sparse upstream IDs: [71, 383, 16275, 105, 15406, 100257, 100276].
-- `densify` reassigns contiguous 0-based IDs `0..6` in catalog row order without changing spellings.
example :
    [71, 383, 16275, 105, 15406, 100257, 100276].map cl100kParent.toDenseNat? =
      [some 0, some 1, some 2, some 3, some 4, some 5, some 6] ∧
    (List.range 7).map cl100kParent.fromDenseNat? =
      [some 71, some 383, some 16275, some 105, some 15406, some 100257, some 100276] := by decide

-- Lookup and decoding commute with densification, preserving the exact byte spelling.
example :
    cl100kDense.lookupNat? .ordinary (utf8 "he") = some 1 ∧
    cl100kDense.lookupNat? .special (utf8 "<|endoftext|>") = some 5 ∧
    cl100kDense.decodeNat? .ordinary 1 = some (utf8 "he") ∧
    cl100kDense.decodeNat? .special 5 = some (utf8 "<|endoftext|>") ∧
    (cl100kParent.toDense cl100kHeId).erase = 1 ∧
    cl100kParent.fromDense (cl100kParent.toDense cl100kHeId) = cl100kHeId := by decide

-- Densification is a renumbering, NOT a row-preserving inclusion (`Included`).
example : ¬ cl100kParent.Included cl100kDense := by
  intro hincl
  have h := hincl (id := 71) (row := .spelled .ordinary [0x68]) (by decide)
  exact (by decide : cl100kDense.row? 71 ≠ some (.spelled .ordinary [0x68])) h

/-! ## 3. Relational segmentation, byte spans, and non-BPE scope boundary -/

-- Neither byte fragment of `"€"` is valid standalone UTF-8, yet their concatenation is `"€"`.
example :
    String.fromUTF8? euroLead.toByteArray = none ∧
    String.fromUTF8? euroTail.toByteArray = none ∧
    String.fromUTF8? (euroLead ++ euroTail).toByteArray = some "€" := by decide

private def restrictedEuroPieces : List (Piece cl100kRestriction.Id) :=
  [⟨(cl100kRestriction.create? 16275).get (by decide), euroLead⟩,
   ⟨(cl100kRestriction.create? 105).get (by decide), euroTail⟩]

private theorem restrictedEuroParsed :
    cl100kRestriction.Parse restrictedEuroPieces euro := by
  rw [Compiled.parse_iff]
  refine ⟨?_, rfl⟩
  simp [restrictedEuroPieces, Compiled.family, Compiled.decode?]
  decide

private def parentEuroSplit : List (Piece cl100kParent.Id) :=
  restrictedEuroPieces.map (Piece.map (Compiled.embed cl100kRestriction_included))

private def parentEuroSingle : List (Piece cl100kParent.Id) :=
  [⟨(cl100kParent.create? 15406).get (by decide), euro⟩]

-- Both the embedded 2-piece split AND the 1-piece `"€"` token are valid relational parses
-- of the same input bytes in `cl100kParent`. `Compiled.Parse` enforces no BPE merge priority.
example :
    cl100kParent.Parse parentEuroSplit euro ∧
    cl100kParent.Parse parentEuroSingle euro := by
  refine ⟨Compiled.parse_embed cl100kRestriction_included restrictedEuroParsed, ?_⟩
  rw [Compiled.parse_iff]
  refine ⟨?_, by decide⟩
  simp [parentEuroSingle, Compiled.family, Compiled.decode?]
  decide

-- Transporting the 2-piece parse into the dense vocabulary preserves the parse and byte intervals.
private def denseEuroSplit : List (Piece cl100kDense.Id) :=
  parentEuroSplit.map (Piece.map cl100kParent.toDense)

example : cl100kDense.Parse denseEuroSplit euro :=
  (cl100kParent.parse_toDense_iff parentEuroSplit euro).mpr
    (Compiled.parse_embed cl100kRestriction_included restrictedEuroParsed)

example :
    (locate 4 denseEuroSplit).map (fun item => (item.start, item.stop, item.token.lexeme)) =
      [(4, 6, euroLead), (6, 7, euroTail)] := by decide

-- `parse_slice` certifies that every located piece recovers its exact slice from `euro`.
example {item : Silmaril.Formats.Tokenization.Literal.Scanner.Located UInt8 cl100kDense.Id}
    (mem : item ∈ locate 4 denseEuroSplit) :
    (euro.drop (item.start - 4)).take (item.stop - item.start) = item.token.lexeme :=
  (Compiled.parse_slice
    ((cl100kParent.parse_toDense_iff parentEuroSplit euro).mpr
      (Compiled.parse_embed cl100kRestriction_included restrictedEuroParsed))
    mem).2.2.2

/-! ## 4. Negative regressions: misses, namespace mismatches, bounds, and bad catalogs -/

-- Namespace misses: special tokens are invisible to `.ordinary` lookup and decode.
example :
    cl100kParent.lookupNat? .ordinary (utf8 "<|endoftext|>") = none ∧
    cl100kParent.decodeNat? .ordinary 100257 = none ∧
    cl100kParent.lookupNat? .special (utf8 "he") = none := by decide

-- Missing keys in the restriction and outside the finite 7-row tiktoken slice.
example :
    cl100kRestriction.lookupNat? .ordinary euro = none ∧
    cl100kParent.lookupNat? .ordinary (utf8 "world") = none := by decide

-- Absent sparse IDs and out-of-range dense positions return `none`.
example :
    cl100kRestriction.create? 15406 = none ∧
    cl100kParent.toDenseNat? 999 = none ∧
    cl100kParent.fromDenseNat? 7 = none ∧
    cl100kDense.row? 7 = none := by decide

-- `Compiled.ofRows?` rejects duplicate IDs and duplicate spellings within the same namespace.
example :
    (Compiled.ofRows? [(10, .spelled .ordinary [0x41]), (10, .unspelled)]).isNone = true ∧
    (Compiled.ofRows? [(10, .spelled .ordinary [0x41]), (11, .spelled .ordinary [0x41])]).isNone =
      true := by decide

end Silmaril.Formats.Cookbook.TiktokenVocabulary
