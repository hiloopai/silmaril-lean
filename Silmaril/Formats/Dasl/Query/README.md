# DASL queries

`Silmaril.Formats.Dasl.Query` provides a small typed query API over abstract
DASL values. `Step.field` addresses a dictionary member and `Step.index`
addresses a zero-based list element. `follow` is parameterized by the
`Accessor` class, so a profile can supply its own object representation. The
ordinary `Dasl.Value` instance uses the dictionary and list constructors.

`QueryOps.path`, `QueryOps.compose`, `QueryOps.orElse`, `QueryOps.each`, and
`QueryOps.mapEach` cover single-result paths and the common jq-style fan-out
case. `null` remains a present value because absence is represented by
`Option.none`.

`dasl_query` is an extensible simplification registry. Core dictionary and list
routing equations are registered by `Thms`. A downstream accessor can register
its own `Accessor.step` equations and prove a nested path with
`simp only [dasl_query]`, without exposing its representation.

`Silmaril.Formats.Dasl.Query.Json` keeps three observations separate.
`AstEquivalent` compares parsed ordered JSON trees, `Parsed` relates source
bytes to the result of `JsonWire.parse?`, `Normalized` means that the source
bytes equal the deterministic `JsonWire.encode` spelling, and `ByteEquivalent`
compares the actual `Bytes`. `toDasl` and its inverse theorem connect the exact
JSON AST to the existing `JsonDasl.rfc` codec. `SourceDaslEquivalent` packages
a parsed byte witness with the corresponding DASL value.

The existing source-bound DASL JSON format uses kernel-readable `KBytes` and
`Source.Document`, with generated entry points such as `Build.source` and
`Build.parsed` from `dasl_json`. `SourceDocumentEquivalent` aliases that
proof-facing relation. A theorem connecting `Source.Document` directly to the
`JsonWire` `Parsed` relation is outside this slice because the source format
checks spans, token spelling, decoded keys, and DASL values independently.
This slice does not claim a universal byte-preserving JSON-to-dictionary
conversion or a complete jq language.

Build the checks with

```text
lake build --wfail +Silmaril.Formats.Dasl.Query.Checks
```
