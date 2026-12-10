# Ordinary `.tiktoken` artifact reader

`Silmaril.Formats.Tokenization.Tiktoken.read` consumes a `ByteArray` and returns
ordinary rows in source order or the first error with a one-based physical line
number. Each row contains the decoded bytes and the original rank as a `Nat`.
That number is also the upstream ordinary token ID. Rank gaps and out-of-order
rows are allowed. The reader does no file I/O or hash verification.
[Lean reader][reader] · [Pinned Rust vocabulary construction][rust-construction]

## Strict profile

The empty file is accepted. A nonempty file consists of LF-separated rows with
an optional final LF. Each row is a nonempty canonical padded RFC 4648 standard
Base64 field, one ASCII space, and a decimal field matching `0|[1-9][0-9]*` in
the range `0` through `4294967295`. The decoded spelling is a nonempty sequence
of arbitrary bytes. The Base64 codec's `decode?_eq_some_iff` proves exact
acceptance of its canonical encoder's image, including zero unused pad bits.
[RFC 4648, §§3–4][rfc] · [Shared Base64 codec][base64]

The reader reports invalid UTF-8 in the row text first, then incorrect field
shape (including blank rows and extra spaces), invalid Base64, and invalid or
out-of-range rank. Spellings and ranks must each be unique. If a row repeats
both, the repeated spelling takes precedence. A duplicate diagnostic includes
the original occurrence's line. A failure returns only the diagnostic.

## Boundary with tiktoken 0.12.0

The pinned Python dumper writes standard Base64, one space, a decimal rank and
LF, sorted by rank. The Python loader uses `bytes.splitlines()`, skips empty
lines and applies `line.split()`, `base64.b64decode()` with default validation
and Python `int()`. The strict reader rejects CRLF, blank rows, alternate field
whitespace, permissive Base64 spellings and alternate integer spellings such
as `+1`, `01` and `1_0`. The Python loader overwrites repeated byte keys and
can return different byte keys with the same rank. The pinned Rust constructor
checks for rank collisions when it inverts the ordinary map. The strict reader
checks both kinds of duplicate while reading. The `u32` range comes from the
Rust type. The reader accepts its maximum value as data. A BPE model will need
to account for its additional use as a missing-merge sentinel in upstream's
short-piece algorithm. [Pinned Python loader and dumper][loader] · [Pinned Rust rank and merge code][rank] · [Pinned Rust vocabulary construction][rust-construction]

The encoding constructors supply the named special map and `pat_str`
separately from the ordinary file. The Python API supplies runtime choices
such as `allowed_special`, `disallowed_special` and Unicode error handling.
An encoding profile can pin the source revision, artifact identity, special
map, and pattern and regex semantics together. Per-call choices belong to the
runtime interface. [Pinned encoding definitions][encodings] · [Pinned Python runtime][runtime] · [Pinned upstream tests][tests]

## Offline checks and follow-up

```sh
lake build --wfail +Silmaril.Formats.Tokenization.Tiktoken.Examples
```

The Lean examples use synthetic rows. The [existing fixture audit][fixtures]
records the `cl100k_base` and `o200k_base` source revision, artifact URLs and
SHA-256 hashes. Upstream publishes its source under MIT. Redistribution terms
for the separately hosted vocabulary files are unverified. A migration can
read hash-checked copies supplied locally, compare the decoded pairs with the
existing audited rows, and keep synthetic Lean checks offline. [Pinned source license][license]

A later catalog adapter can use each original rank as the ordinary ID. For a
checked shard, lookup can produce an ID in the shard's `Compiled` catalog.
An identity lift to another checked catalog needs `Compiled.Included` for the
full rows. A mapped lift can use the checked `Densify` transport and keep the
source rank as merge priority even when the stored ID changes. A local hit
certifies membership in the shard where it was checked. An ambient lift needs
row agreement with that ambient catalog. [Typed catalog and parses][catalog-pr] · [Densification][dense-pr] · [Restriction lattice][restriction-pr]

Rank BPE is a subsequent increment. Start from a byte piece, specify whole-piece
lookup, the least-rank adjacent merge and its leftmost tie-break, and the
missing-singleton case. Then prove concrete identity and mapped lifts for
successful runs and byte spans. Deterministic agreement needs preservation of
the relevant decisions, including misses that could become new candidates.
[Pinned Rust BPE][rank] · [Pinned ordinary encoder][ordinary-encode]

[reader]: ../../../../Silmaril/Formats/Tokenization/Tiktoken/Defs.lean
[base64]: ../../../../Silmaril/Encoding/Base64.lean
[fixtures]: tiktoken-vocabulary.md
[rfc]: https://www.rfc-editor.org/rfc/rfc4648#section-3
[loader]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tiktoken/load.py#L148-L172
[rank]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L15-L87
[ordinary-encode]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L232-L245
[rust-construction]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/src/lib.rs#L490-L517
[encodings]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tiktoken_ext/openai_public.py#L75-L120
[runtime]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tiktoken/core.py#L63-L133
[tests]: https://github.com/openai/tiktoken/tree/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/tests
[license]: https://github.com/openai/tiktoken/blob/97e49cbadd500b5cc9dbb51a486f0b42e6701bee/LICENSE
[catalog-pr]: https://github.com/hiloopai/silmaril-lean/pull/6867
[dense-pr]: https://github.com/hiloopai/silmaril-lean/pull/6874
[restriction-pr]: https://github.com/hiloopai/silmaril-lean/pull/6877
