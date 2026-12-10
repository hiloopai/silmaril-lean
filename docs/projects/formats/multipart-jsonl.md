# Checked multipart JSONL pages

The root Lake package includes a two-page JSON Lines example. A consumer imports an explicit
page module and can reduce its typed values in Lean. A separate concordance module checks the
pages against the local binary input.

```sh
lake build --wfail +MultipartJsonlExample.Consumer
lake build --wfail MultipartJsonlPages MultipartJsonlConcordance
make multipart-jsonl-check
```

## Layout and addresses

[Multipart.Defs](../../../Silmaril/Formats/Multipart/Defs.lean) defines the manifest schema
`silmaril.multipart/1` and a planner that takes consecutive item lengths in wire bytes.
It greedily fills each group subject to positive item-count and byte limits. Zero-length
and oversized items are errors. Empty input yields zero groups. The planner decides
geometry, and the format adapter supplies item boundaries and validates contents.

A manifest names a caller-chosen Lean root, a versioned format, a versioned parser
convention, a source descriptor, the limits and ordered group references. Within that
manifest, a group is identified by its zero-based ordinal and has an explicit Lean
module address. The manifest records the group's first item ordinal, item count and
half-open wire range. `ItemIndex` and `ByteOffset` distinguish item positions from
octet boundaries. Use distinct Lean roots to keep several layouts or source revisions in
one environment. A locator and byte count describe the input. The optional algorithm and
digest identify a candidate input for external verification.

This static source layout illustrates the output shape for a generator. The producer
modules each export `page : Jsonl.Page` and import the shared backend. The consumer's
header contains only its selected page.

```lean
module

public import MultipartJsonlExample.Page0
```

[Page0](../../../examples/multipart-jsonl/MultipartJsonlExample/Page0.lean) embeds the first
12 bytes of the fixture. [Page1](../../../examples/multipart-jsonl/MultipartJsonlExample/Page1.lean)
embeds the remaining nine. [Index](../../../examples/multipart-jsonl/MultipartJsonlExample/Index.lean)
imports only the generic manifest definitions. In a fresh Lake replay, building
[Consumer](../../../examples/multipart-jsonl/MultipartJsonlExample/Consumer.lean) emits only
`Page0.olean` and `Consumer.olean` among the fixture modules. The consumer checks the
second local token against the exact decimal with sign negative, coefficient 120 and
exponent −2, at wire bytes `[6, 11)`. [Checks](../../../examples/multipart-jsonl/MultipartJsonlExample/Checks.lean)
independently imports Page1 and checks the unterminated null at `[17, 21)`.

## Wire convention and failure boundary

[Jsonl.Defs](../../../Silmaril/Formats/Multipart/Jsonl/Defs.lean) uses format `jsonl/1`
and parser convention `jsonwire.rfc8259.lf/1`. It uses the existing byte framer in
`JsonLines.Records` and passes each complete line's text to `JsonWire.parse?`.

- LF (0A) alone splits the input. CR (0D), including the CR of CRLF, stays in the
  text passed to JsonWire. JSON whitespace may contain CR, and a raw CR in a
  quoted string is invalid. One LF contributes one byte to a group's wire range.
- The last line may end at EOF. A final LF supplies the prior line's terminator,
  with no extra record. Empty input yields zero records. Each record stores its
  text span and a flag indicating whether LF immediately follows it.
- Empty and single-CR lines are rejected as `blankLine`, with their full text span.
  Other whitespace-only lines reach JsonWire and produce `invalidJson`.
- Parsing stops on the first rejected physical line. `invalidJson` covers JSON and
  UTF-8 rejection. JsonWire returns no position within the rejected line, so the
  diagnostic gives the item's ordinal and its half-open text range in absolute wire
  bytes, excluding LF. A multi-byte character counts by octets. JSON that crosses
  LF boundaries is parsed as separate line texts.
- The values preserve JsonWire's ordered duplicate members, UTF-16 units, and
  exact decimal fields. Whitespace and lexical spellings can be recovered from the
  embedded wire bytes. The AST projection alone discards trivia and distinctions
  such as an escaped versus literal spelling of a code unit.

Try the local Lean planner on a file with explicit per-group bounds.

```sh
lake build --wfail +Silmaril.Formats.Multipart.Jsonl.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tools/multipart-jsonl/MultipartJsonlPlan.lean examples/multipart-jsonl/source.jsonl 2 12
```

The planner reads the file in memory, checks grouping limits and parses the records
before printing the format, parser convention and group coordinates in source order.
Its stdout is a geometry report. The checked fixture supplies the Lean page and index
sources.

## What Lean and Lake check

Each page stores literal wire bytes and typed JsonWire records. The kernel checks the
`Jsonl.Page` fields for byte length, record count and equality to the parser result at
the declared origins. `page.tokens` uses the existing `KTokens.ofList`. A host emitter
can propose the same declarations and proofs. Successful host planning alone supplies
no proof.

[Concordance](../../../examples/multipart-jsonl/MultipartJsonlExample/Concordance.lean)
is an independent witness. It compares the `include_bytes` bytes with the concatenation
of the two pages, recomputes group geometry from the included source, and ties the
result to the index and page constants. It also checks source length and convention
metadata. These equalities concern the bytes embedded at elaboration time. The
file read is performed by Lean's host elaborator. The SHA-256 identifier is metadata
and can be compared with `sha256sum examples/multipart-jsonl/source.jsonl`. A digest
match is a hash check. The Lean equality directly compares the bytes.

The root Lake config declares the input as binary and uses `needs` on the concordance
library. [The replay](../../../scripts/multipart-jsonl/check.py) copies those Lake stanzas
and the fixture into a fresh local build directory, reusing already compiled shared
dependencies. After the initial successful build, it edits only the source file,
changing `-1.20` to `-1.21` while leaving length and layout fixed. Lake must compile the
witness again and reject `sourceBytes_eq`. Restoring the file must pass. The normal
`make check` target runs this replay when the multipart targets are in scope. The
replay runs without downloading build caches or requiring outside services.

A standalone page proves a local decode at its declared origins. Import the independent
witness when a conclusion needs the fixture's source concordance. Build invalidation
belongs to Lake and is exercised by the replay. Lean's theorems quantify over embedded
bytes and provide no filesystem freshness, producer provenance, digest authentication,
general parser or grouping correctness, or schema validation.

## Adapter and registry hand-off

The optional index can be read before choosing Lean imports. A later registry integration
can use a manifest group reference to generate the consumer header, then associate a
pre-imported declaration with that reference and a format-specific check such as
`page.decoded`. A source-level claim would also carry the corresponding concordance
proof or other evidence for the source bytes. A module name in metadata cannot load
that module into an already elaborated consumer. This slice leaves registry storage,
registration and tactic dispatch to the core registry workstream.

JSON, CBOR, DASL and binary callers can supply their own framing lengths, format and
parser identifiers, and typed page payloads. An external ELF caller can reuse the
manifest and group addresses and attach its own byte-slice or reader witness. Each
adapter defines which byte range an item occupies and which local check it supports.
Schema consumers can layer validation for a named fixed dialect and grammar over that
adapter's values. The manifest imposes no shared denotational AST or schema semantics.

The next emitter increment can take an explicit source path, Lean root, bounds and
output directory. It can use the same local Lean planner to emit page sources from
the selected spans, an index, and a concordance module reading a declared Lake input.
It should compare regenerated output deterministically and keep the explicit consumer
headers. The inline selected-constant frontend and typed single-value path API have
separate review scopes. [Inline JSON PR](https://github.com/hiloopai/silmaril-lean/pull/6885)
and [typed path PR](https://github.com/hiloopai/silmaril-lean/pull/6884).

## Fixture timings

On the pinned Lean nightly (x86-64 Linux, one Lean thread), five runs with shared
dependencies already built gave these median wall times for the 21-byte fixture.
Page compilation includes writing a new `.olean`. Consumer and baseline runs
elaborate without writing artifacts. The baseline imports the same backend and
checks a trivial equality, so it includes the shared import cost.

| Phase | Median wall time | Public Lake `.olean` |
| --- | ---: | ---: |
| Page0 producer | 0.58 s | 16,400 bytes |
| Page1 producer | 0.59 s | 14,536 bytes |
| Selective consumer | 0.62 s | 8,400 bytes |
| Backend-only baseline | 0.58 s | — |

```sh
export LEAN_NUM_THREADS=1
lake build --wfail MultipartJsonlPages MultipartJsonlConcordance
d=$(mktemp -d)
root=examples/multipart-jsonl
pages=$root/MultipartJsonlExample
printf 'module\npublic import Silmaril.Formats.Multipart.Jsonl.Defs\nexample : (0 : Nat) = 0 := rfl\n' > "$d/Baseline.lean"
for run in 1 2 3 4 5; do
  for page in Page0 Page1; do
    lake env /usr/bin/time -f "$page %e s %M KiB" lean -R "$root" \
      -DautoImplicit=false -DwarningAsError=true -o "$d/$page.olean" "$pages/$page.lean"
  done
  for file in "$d/Baseline.lean" "$pages/Consumer.lean"; do
    lake env /usr/bin/time -f "$file %e s %M KiB" lean \
      -DautoImplicit=false -DwarningAsError=true "$file"
  done
done
wc -c .lake/build/lib/lean/MultipartJsonlExample/{Page0,Page1,Consumer}.olean
lake env lean --deps "$pages/Consumer.lean"
```

These timings describe a small fixture and include Lean startup and shared imports.
