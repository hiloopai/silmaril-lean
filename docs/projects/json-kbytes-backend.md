# JSON demo: KBytes cursor and KTokens traversal

`Silmaril.Formats.JsonDemo.KLexer` and `Silmaril.Formats.JsonDemo.KParser`
extend the JSON parser demo with a `KBytes`-backed lexer and a `KTokens`-based
grammar traversal. They share all token kinds, error kinds and value types with
the original `JsonDemo` modules; no definitions are duplicated.

## Modules

| Import | Contents |
| --- | --- |
| `Silmaril.Formats.JsonDemo.KLexer.Defs` | `KCursor`, `KToken`, `KLexed`, `klex`, `klexBytes` |
| `Silmaril.Formats.JsonDemo.KParser.Defs` | `KTokenCursor`, `kParseTokens`, `kparse`, `kparseBytes` |
| `Silmaril.Formats.JsonDemo.KLexer.Tests` | differential `#guard` checks and kernel `rfl` examples |

## Entry points

```lean
import Silmaril.Formats.JsonDemo.KParser.Defs
open Silmaril.Formats.JsonDemo

-- From a KBytes buffer (e.g. file contents read with include_bytes):
#eval kparse myKBytes

-- From a byte list (leaf-packs into a single KBytes node):
#eval kparseBytes ("{\"ok\":[true,-0.25E+03]}".toUTF8.data.toList)

-- Lex only, keeping spans:
#eval klexBytes ("[1, 2]".toUTF8.data.toList)
```

## KBytes cursor

`KCursor { kbytes : KBytes, offset : Nat }` reads individual bytes via
`KBytes.get? : KBytes → Nat → Option UInt8`, which descends the binary tree
in O(log n) steps per byte.  The cursor advances only after recognising each
byte; advances are always forward and bounded by the buffer length.

Fuel for `kLexLoop` is `kbytes.len + 1`; for `kSkipDigitsAux` it is
`kbytes.len - offset + 1`.  Both are computed at call sites with no separate
configuration parameter.

**UTF-8 decoding** uses `KBytes.slice offset (min 4 remaining)` to materialise
at most four bytes into a `ByteArray`, then delegates to Lean's
`ByteArray.utf8DecodeChar?`.  Only in-bounds bytes are sliced.

## Span API

Each significant token is a `KToken { kind : TokenKind, span : Span }`.
The span `[span.start, span.stop)` is recorded as:

```
tokenStart := cursor.offset           -- before first byte consumed
span.length := rest.offset - tokenStart  -- after last byte consumed
```

Both endpoints come directly from cursor positions; no inference from the start
of the next token occurs.  Whitespace is not represented in the token sequence.

`KLexed.toLexed : KLexed → Lexed` projects to the original layout (token start
only) for callers that do not need spans.

### Sub-tree spans via cursor index

The grammar parser exposes `KTokenCursor { tokens : KTokens KToken, offset : Nat }`.
To recover the byte range of a parsed sub-tree, record `cursor.offset` before
and after the recursive call and slice `KLexed.tokens`:

```lean
let startIdx := cursor.offset
let (value, rest) ← KInternal.readValue endOffset fuel cursor
let subtreeTokens := lexed.tokens.slice startIdx (rest.offset - startIdx)
```

The span of that sub-tree in bytes is
`[subtreeTokens.get? 0 |>.map .start, subtreeTokens.toList.getLast? |>.map .stop]`.

## KTokens traversal

`KTokenCursor` holds an index into a `KTokens KToken` sequence.  `get?` and
`advance` are the only operations; no list splitting or concatenation occurs.
`KTokens.get? : KTokens τ → Nat → Option τ` takes O(log n) steps on the
balanced binary tree.

The grammar is structurally identical to `JsonDemo.Internal` but reads from
`KTokenCursor` instead of `List Token`.  Fuel is `2 * tokens.size + 1`
(unchanged from the list backend).

## Correctness scope

The same disclaimers as the list backend apply:

- General soundness, completeness and fuel adequacy are **unproved**.
- Agreement with the RFC 8259 grammar is not machine-checked.
- The two backends agree on token kinds, start offsets and error kinds on all
  `#guard` examples; this is checked by differential tests in `KLexer.Tests`,
  not proved for all inputs.

Additionally:

- **KBytes ↔ List UInt8 equivalence**: `klex kbytes` and `lex kbytes.toList`
  agree on kinds, start offsets and errors on `#guard` examples; not proved in
  general.  A two-pass equivalence proof (PR #6670) for the list lexer is a
  separate lane and does not cover the KBytes path.
- **Span correctness**: each `KToken.span` records the bytes consumed by that
  token; the invariant `span.start + span.length = next-token-start-or-endOffset`
  is verified on examples by `spansContiguous` in `KLexer.Tests`, not proved.

## Representation alternatives

The current design is a minimal extension of the list backend.  Subsequent
developments may consider:

**Binary/n-ary token trees** — replace the left-packed `KTokens` sequence with
a balanced n-ary tree that mirrors the JSON value structure (array → n-ary
node, object → keyed n-ary node, scalar → leaf).  Span ranges then nest, and
sub-tree lookup is O(log n) rather than O(k) for a subtree of k tokens.

**Object shape variants** — the current grammar preserves duplicate keys in
source order.  Alternative shapes: (1) a sorted map with duplicate rejection
(`Extensional` mode in `Silmaril.Formats.Json`), (2) a last-wins map, (3) an
ordered map with a collision oracle.  The `KParser` grammar produces the
source-order list; callers may post-process.

**CST / source trivia** — whitespace is currently discarded.  Retaining it
would require a separate `Trivia` token kind and a parallel list or tree
alongside the significant tokens.  The span API already supplies the byte range
of each significant token; gap bytes between consecutive token spans are
whitespace or comment bytes and can be recovered from the original `KBytes`
without rescan.

**JSONL / streaming** — slicing `KBytes` at record boundaries and calling
`klex` on each slice is straightforward.  The footprint of `KLexed` and the
result `Value` accumulate per record; the caller controls deallocation.

## Checks and scope

```sh
lake build --wfail +Silmaril.Formats.JsonDemo.KLexer.Tests
make check CHECK_TARGETS=+Silmaril.Formats.JsonDemo.KLexer.Tests
```

The test module runs both `klex`/`lex` and `kparse`/`parse` differentially on
valid inputs, Unicode boundaries, malformed sequences, edge cases and grammar
errors.  Closed examples use `rfl`; open examples use `#guard`.
