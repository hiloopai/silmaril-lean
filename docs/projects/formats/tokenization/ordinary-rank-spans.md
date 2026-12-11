# Typed ordinary rank BPE for one byte piece

`RankedVocabulary` adapts a checked `Compiled` vocabulary. Every ordinary
spelling ID must fit in `UInt32`. `rankLookup_toNat` checks that conversion
preserves the original ID on hits and preserves misses. The sentinel
`0xffffffff` can be a final ID or a whole-piece hit. The reference excludes
it from eligible adjacent merges.

`encodePieces?` returns typed IDs with their spelling bytes.
`encodePieces_ranks` shows that projecting those IDs to ranks gives the
reference `encodePiece?` result on all inputs, including failure. This
carries the whole-piece shortcut and the least eligible rank with leftmost
tie breaking. `encodePieces_total_iff` characterizes success by ordinary
lookup coverage of the chunks selected by that policy.
`encodePieces_total` gives singleton coverage of the input bytes as a
sufficient premise. `encodePieces_decode` recovers the input by decoding each
returned ID in the ordinary namespace and concatenating the spellings.
[Definitions][defs] · [Theorems][theorems] · [Reference policy][reference]

`encodeSpans?` locates the pieces at a caller-supplied offset.
`encodeSpans_sound` ensures the pieces form a `Compiled.Parse` and their
half-open intervals tile the input from that offset. In the endpoint
equation, the first start is the caller's offset, each next start is the
previous stop, and the last stop is the offset plus input length. An empty
piece covers the empty interval. `Compiled.parse_slice` recovers each
reported lexeme by slicing the input at its interval. [Theorems][theorems] ·
[Relational parse laws][parse]

## Relational lift

`encodePieces_lift_included` maps the result under a row-preserving
`Compiled.Included` proof. `Compiled.embed` keeps the original natural IDs.
`encodePieces_lift` accepts an explicit typed ID map and requires each
successful source ordinary lookup to hit the mapped ID at the same bytes in
the loaded vocabulary. Both theorems conclude a loaded `Compiled.Parse` with
the same lexemes and spans. A parse witnesses the denotation of that token
sequence regardless of merge priority. Deterministic agreement across
catalogs would also need control of the whole-piece shortcut, the winning
eligible pair and leftmost ties at each merge step, and final lookup. The
checked competing-pair example preserves all rows and changes the result on
`61 62 63` from IDs `[5, 12]` to `[10, 4]`. [Theorems][theorems] ·
[Examples][examples] · [Reference examples][reference-examples]

## Checked fixture

The cl100k ordinary shard encodes the raw piece `68 65 ac` from offset 9
as ID 383 at `[9, 11)` and ID 105 at `[11, 12)`. The adjacent `68 65`
merge is eligible even though the fixture lacks singleton `65`.
`shardLifts` uses the inclusion into the assembled cl100k fixture.
`mappedPieces` carries the same byte slices from a local two-row subset with
IDs 0 and 1 into the ordinary shard, reversing the relative ID order.
`shardUnknownByte` checks failure for `ff`. The examples use only the
audited slice and take caller-supplied byte boundaries. They cover ordinary
piece encoding and relational validity. [Examples][examples] ·
[Fixture audit][fixture]

```sh
lake build --wfail +Silmaril.Formats.Tokenization.BPE.Vocabulary.Examples
```

[defs]: ../../../../Silmaril/Formats/Tokenization/BPE/Vocabulary/Defs.lean
[theorems]: ../../../../Silmaril/Formats/Tokenization/BPE/Vocabulary/Thms.lean
[parse]: ../../../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Thms.lean
[examples]: ../../../../Silmaril/Formats/Tokenization/BPE/Vocabulary/Examples.lean
[reference]: ../../../../Silmaril/Formats/Tokenization/BPE/Defs.lean
[reference-examples]: ../../../../Silmaril/Formats/Tokenization/BPE/Examples.lean
[fixture]: tiktoken-vocabulary.md
