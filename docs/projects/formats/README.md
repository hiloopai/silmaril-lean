# Data formats and storage

[All projects](../README.md)

[Text and markup](#text-and-markup) ·
[Binary formats and compression](#binary-formats-and-compression) ·
[Collections and content addressing](#collections-and-content-addressing)

## Text and markup

Start with the [parsing prelude](../../formats/standard-parsing-prelude.md) for public Lean
entry points, [JSON and jq](../../formats/json/README.md) for structured text, or
[encoding primitives](encodings.md) for byte encodings. The [tokenization](tokenization.md)
guides cover the [tiktoken reader](tokenization/tiktoken-format.md),
[vocabularies](tokenization/tiktoken-vocabulary.md) and
[byte pair encoding](tokenization/ordinary-rank-spans.md).

- **[Format languages](format-languages.md)** — Byte languages of UTF-8, JSON (RFC 8259,
  depth-bounded), JSON Lines and NDJSON, JSON event streams, well-formed CBOR, CBOR values and
  the DRISL / ATProto-core profiles, each with a proved decision procedure, named assumptions
  and streaming acceptors.
- **[Legacy character encodings](charsets.md)** — Strict decoders for ISO/IEC 8859 (parts
  1–11, 13–16), windows-1252 (Microsoft and WHATWG profiles), 21 IBM EBCDIC code pages,
  UTF-EBCDIC (UTR #16) and Shift_JIS (JIS X 0208, Windows-31J and WHATWG profiles), generated
  from pinned Unicode, ICU and WHATWG tables, with kernel-checked coverage and byte renamings.
- **[Browser HTML parsing](html-browser.md)** — WHATWG HTML §13.2 (pinned snapshot) on a
  stated subset: tokenizer, implied document elements, end tags, adoption-agency repair (and a
  named non-standard simplification), fragments; unsupported features reported separately from
  rejection; kernel-checked repair examples, 203 vendored html5lib cases and an opt-in run over
  all 1,973 WPT tree-construction fixtures (603 exact, 0 mismatches).
- **[CSS Syntax Level 3](css-syntax.md)** — Bytes to CSS tokens, component values, rules and
  declarations by the algorithms of CSS Syntax Level 3 (W3C CRD 2026-10-01): §3.2 encoding
  choice with the Encoding Standard UTF-8 decoder, the §4 tokenizer with spans, the §5 parser
  and every §5.4 entry point as a partial function on bytes, parse-error diagnostics,
  kernel-checked examples and executable tests.
- **[XML and SVG documents](xml-svg.md)** — Bytes to namespace-well-formed XML 1.0 documents
  (XML 1.0 Fifth Edition, Namespaces in XML 1.0 Third Edition) with a bounded parser (no entity
  expansion, no retrieval, depth limit), and an SVG document tree (SVG 2 CR 2026-10-06 element
  index) with foreign subtrees and namespace-classified attributes; partial functions on bytes,
  kernel-checked examples and executable tests.

See also [Token-partition manifests for JSON and JSON Lines](../json-partition.md).

## Binary formats and compression

For individual decoders, see [Brotli](brotli-stream.md), [LZ4](lz4-linked-frame.md) and
[Zstandard](zstd-checked-frame.md). For columnar formats, see
[Databases and analytics](../databases/README.md#tables-and-columnar-data).

- **[ASN.1 and DER](asn1.md)** — The X.690 DER tag-length-value relation with a sound and
  complete decoder, schema codecs with lawfulness theorems, and the universal and time types of
  the X.509 profile.
- **[Thrift Compact values](thrift-compact.md)** — Bounded scalar and header readers for
  Parquet metadata, with varint wire and round-trip theorems.
- **[tar archives](tar.md)** — POSIX ustar headers and archives with a proved create/extract
  round trip, GNU tar known answers, and `.tar.gz`.
- **[Lossless compression](compression.md)** · [evidence](deflate-zlib-gzip.md) — A
  decoder/codec/container/streaming framework; DEFLATE (with an independent RFC 1951 semantics
  the decoder is proved sound and complete for), zlib, gzip (structured headers), CRC-32 and
  Adler-32 proved against their definitions, append laws, output bounds, a zlib 1.3.1 streaming
  inflater model proved sound and complete, and the xxHash checksums.

## Collections and content addressing

See the [content addressing guide](../../content-addressing.md) for DASL, AT Protocol, content
arenas and Git.

- **[Finite maps and sets](finmaps.md)** — Kernel-reducible byte tries (`BytesMap`), range
  maps over `Nat` (`NatRangeMap`) and bit-mask sets (`NatBitSet`) with canonical forms,
  extensional equality and kernel benchmarks.
- **[S-expression arenas](sexp-arenas.md)** — Finite unfolding across map and list encodings,
  rooted observational equivalence, collection and reindexing, internal reference counts, and
  cycles.
- **[Packed node sequences](packed-node-sequences.md)** — Araq-style flat pre-order encoding
  of annotated trees with per-node subtree spans: O(1) skip, decode as a two-sided inverse on
  its image, token/annotation projections, tagged/untagged (CST/AST) adapter, and the
  binary-view round trip.
- **[Cryptography](crypto.md)** — SHA-256 (with an x86-64 refinement) and SHA-1 references,
  an algorithm catalogue with implementation levels and named assumptions, the audit and the
  roadmap.
