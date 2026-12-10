# Bitstream token consumption

Import [`Formats.Tokenization.Bitstream.Thms`][thms] for bit spellings,
checked consumption counts, prefix/suffix laws and literal consumers.
The public view is `List Bool`: `false` is zero, `true` is one, and the head
is the next bit consumed. No packed storage implementation is required.

This follows the existing [byte tokenization API][bytes]. That API fixes
its carrier to `List UInt8`; specializing it to `Bool` is not possible.
The dedicated bit modules retain its terminology and elementary consumption
operations, without copying its full denotation/category algebra or changing
its carrier. `ofBytes` and `postfix_of_bytes` connect existing byte families
at octet boundaries. `grammar` uses the existing [`Grammar.Ebnf.Derives`][grammar]
with `Bool` terminals; it introduces no second grammar semantics.

## Contracts

* `Postfix P input rest` means `input = spelling ++ rest` for some admitted
  `spelling`. `postfix_iff_count` recovers both the in-bounds count and suffix.
  `consumedPrefix_iff_count` relates the prefix and count presentations.
* `Count P input n` requires `n ≤ input.length`; an oversized `take` is not
  successful consumption. `postfix_length_lt` requires a nonempty spelling.
* `PrefixCoherent R` is per **requested token**, equivalently prefix-freeness
  among that token's spellings. It does not distinguish different tokens
  with equal spellings. `Complete` implies this coherence; arbitrary
  nondeterministic grammars need not have a complete Option-valued consumer.
* `consumeLiteral` returns exactly the untouched suffix, or fails.
  `consumeList_append` composes partial consumers. `encodeList` is total;
  `consumeList_literals_eq_some` and `consumeList_literals_eq_none_iff` state
  exactly when its corresponding partial consumer succeeds or fails.
  Empty codes are permitted; no unbounded repetition driver is supplied.
* `finish` requires an empty suffix from a prefix parser.
  `finish_eq_some_iff` separates whole-input success from prefix success.
  This is a whole-input acceptance rule, not a claim of decoder totality.
* `grammar_sequence` decomposes EBNF sequence consumption through an
  intermediate suffix. Derivations remain independent of executable parsers.

The consumers take a known token list. This is not a boundary-finding lexer,
a generic executable EBNF parser, or a theorem that all bit formats share
one grammar or reading order.

## Octet convention and actual code paths

`octetsMSB` expands octets in list order, bit 7 through bit 0 per octet.
Its length is exactly eight times the octet count; it preserves append.
It neither pads nor trims bits. The following paths have different contracts:

| Existing path | Actual order and public connection |
| --- | --- |
| [`Compression/Bits/Bit.lean`][bit] | `Bit := Bool`; standalone `Bit.fromUInt8`/`nToBitsMSB` helpers. These are not the DEFLATE reader's representation. This change does not redirect readers through those helpers. |
| [`Compression/Bits/Bitstream.lean`][readers] and [`BitstreamLemmas.lean`][rep] | `LSBReader.readBit` takes the low buffered bit, then shifts right. `natBits`/`bytesBits` and `LSBReader.Rep` describe this order. `MSBReader` is a separate reader taking the high bit. The external `octetsMSB` view is not a substitute for `bytesBits`. |
| [`Deflate/Huffman.lean`][huffman] | `HuffmanTable.ofLengths` validates lengths/Kraft mass and constructs canonical codes. `readSymbolLSB`/`decodeSymbolLSBAux` accumulate the bits read as `code * 2 + bit`; `writeSymbolLSB` calls `writeCodeMSB`. Thus code significance is MSB-first while octet packing is LSB-first. `readSymbolMSB` is a separate executable path. The indexed path's `readSymbolIdx_eq` already proves agreement with `readSymbolLSB`. |
| [`Deflate/Decompress.lean`][deflate] | `fixedLitLenTable` uses the RFC 1951 fixed lengths; `decodeStep` uses `readSymbolLSB` for literal/length and distance codes, and `readDynamicTables` uses it for the secondary alphabet. `decodeStepIdx_eq` connects the indexed mirror. The new examples call the actual fixed table and symbol reader, not a replacement Huffman decoder. |
| [`Brotli/Huffman/Description/Defs.lean`][brotli] | `Table.readSymbol` uses the shared LSB canonical reader, except singleton tables consume zero bits. `Table.readBounded` commits only a checked matching code and respects a bit budget. Nonempty/progress assumptions cannot cover singleton codes. No new Brotli bridge is proved here. |
| [`Zstd/ReverseBits/{Defs,Thms}.lean`][reverse] and [`Huffman/SingleStream/{Defs,Thms}.lean`][zstd] | `start` removes the highest-set end marker of the final octet. `Cursor.bits` lists the remaining bits in reverse wire-octet order. `read_sound` already relates fields and residual bits; `decode_sound` relates the bounded stream to `StreamWire` and exhausts it. This could feed the bit consumption relation through `Cursor.bits`; no equality with forward `octetsMSB` or new Zstandard adapter is asserted. |
| [`Formats/Binary/{Defs,Thms}.lean`][binary] | `Span`, `Concrete`, `serialize?` and `partitions` concern checked byte ranges and byte reconstruction. They are not a bit grammar and do not track unaligned bit suffixes. `ofBytes` transports a byte denotation, not these byte spans to arbitrary bit spans. |
| [`Calculi/BusyBeaver/BinaryLambda/{Defs,Thms}.lean`][blc] | `encode` emits `00` abstraction, `01` application, and `index + 1` ones followed by zero. Private `parseTerm` uses depth fuel; `parsePrefix` supplies input length and returns a term/suffix. Public `parsePrefix_eq_some_iff` states exact input reconstruction. `decode` additionally requires an empty suffix. The new [BLC tokenization bridge][blc-bridge] checks the requested term against this actual parser and proves exact consumption, soundness, completeness, count recovery, and agreement of `finish parsePrefix` with `decode`. It lives in Calculi because Formats cannot import Calculi. |

## Checked examples and limits

The [Huffman examples][examples] check the RFC 1951 fixed literal `65` (`A`):
canonical code `0x71`, bit spelling `01110001`, LSB-packed wire octet `0x8e`.
They check the actual symbol, bit advance and remaining cursor, including
the next untouched octet. The seven-zero-bit end-of-block code `256` leaves
the high bit of wire octet `0x80` unread. A truncated four-bit candidate
fails. Literal sequence consumption preserves arbitrary appended bit suffixes.
These are bounded symbol examples, not a DEFLATE block/stream grammar proof.
General correspondence for the Huffman reader on arbitrary tables/cursors,
and any corresponding MSB-reader adapter, remains outside this change.

The [BLC examples][blc-examples] reuse the existing `PaperExamples.identity`
and `PaperExamples.omega` (4 and 18 bits). They check a closed program prefix,
arbitrary appended data, truncation, wrong requested term, trailing-bit
rejection, and rejection of padding the four-bit identity to a whole octet.
The bridge is valid for open terms too, because the existing parser accepts
them. No new claim about evaluation, halting, or agreement with an independent
EBNF presentation of all BLC terms is made.

Public format references: [RFC 1951 §§3.1.1, 3.2.6][rfc1951],
[RFC 7932][rfc7932], [RFC 8878 reverse bitstreams][rfc8878], and
[Tromp, Binary Lambda Calculus and Combinatory Logic, §2.5][tromp].

## Thin packed-storage adapter

A later adapter can consume `KBits.toList`, then use the proved consumed
count to obtain the packed suffix with `slice`. Its obligations are that the
list view preserves exact bit length and that slicing projects to list
`take`/`drop`. Matching the external octet convention needs a separate
`toList (ofKBytes bytes) = octetsMSB bytes` theorem. Partial final octets must
retain their exact bit length; padding is not semantic data removal.
No KBits import, shared-storage edit, or packed-performance claim occurs here.

## Build

On the pinned repository toolchain:

```sh
lake build --wfail +Silmaril.Formats.Tokenization.Bitstream.Examples \
  +Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Examples
make check CHECK_TARGETS='+Silmaril.Formats.Tokenization.Bitstream.Examples +Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization.Examples'
```

Both example roots import the corresponding public theorem headers. Long
proofs are in the matching `Proofs` modules. Bounded examples are kernel
checked; no extra axiom or evaluator trust exception is required.

[thms]: ../../../Silmaril/Formats/Tokenization/Bitstream/Thms.lean
[bytes]: ../../../Silmaril/Formats/Tokenization/Thms.lean
[grammar]: ../../../Silmaril/Formats/Grammar/Defs.lean
[bit]: ../../../Silmaril/Formats/Compression/Bits/Bit.lean
[readers]: ../../../Silmaril/Formats/Compression/Bits/Bitstream.lean
[rep]: ../../../Silmaril/Formats/Compression/Bits/BitstreamLemmas.lean
[huffman]: ../../../Silmaril/Formats/Compression/Deflate/Huffman.lean
[deflate]: ../../../Silmaril/Formats/Compression/Deflate/Decompress.lean
[brotli]: ../../../Silmaril/Formats/Compression/Brotli/Huffman/Description/Defs.lean
[reverse]: ../../../Silmaril/Formats/Compression/Zstd/ReverseBits/Thms.lean
[zstd]: ../../../Silmaril/Formats/Compression/Zstd/Huffman/SingleStream/Thms.lean
[binary]: ../../../Silmaril/Formats/Binary/Defs.lean
[blc]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Thms.lean
[blc-bridge]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Tokenization/Thms.lean
[examples]: ../../../Silmaril/Formats/Tokenization/Bitstream/Examples.lean
[blc-examples]: ../../../Silmaril/Calculi/BusyBeaver/BinaryLambda/Tokenization/Examples.lean
[rfc1951]: https://www.rfc-editor.org/rfc/rfc1951#section-3.1.1
[rfc7932]: https://www.rfc-editor.org/rfc/rfc7932
[rfc8878]: https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.3.2.1.2
[tromp]: https://doi.org/10.1142/9789812770837_0014
