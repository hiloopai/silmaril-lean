# Partial time zone databases

Import `Silmaril.Numeric.TimeZone.Database.Defs` for executable queries or
`Silmaril.Numeric.TimeZone.Database.Thms` for the agreement and information laws.
Both expose the API under `Silmaril.Numeric.TimeZone`. The database reuses the
[named-zone transition profile](named-zone-transitions.md) over signed nominal
Unix ticks.

## Supplying entries and running queries

Construct `Database.mk` from a pure function `String → Option DatabaseEntry`.
`DatabaseEntry.zone` holds an existing `NamedZone`, whose finite transition
table can be checked with `NamedZone.ofTransitions?`. `DatabaseEntry.alias`
holds a target key. This is the input seam for a future format adapter. A
producer resolves any duplicate source entries before supplying the lookup
function. Keys are case-sensitive opaque strings in a single namespace. The
key of a record determines lookup, and `NamedZone.name` is payload metadata.

`Database.query` takes a `Database.Query` with a key, a maximum alias-hop count,
and either `Operation.toLocal` or `Operation.resolveLocal`. Both operations
accept the same typed units as `NamedZone`. The `Observation` has a trace and an
`Except LookupError` result. A successful forward lookup returns an optional
wall coordinate, with `none` for an instant outside the record's half-open UTC
support. A successful inverse lookup returns the named-zone classification.
`noSolution` means there is no covered preimage, as in a transition gap or a
reading outside the image of the covered interval. `ambiguous` retains every
covered preimage in chronological order.

## Alias resolution and dependencies

Resolution reads the requested key first. Each followed alias costs one hop,
so a query reads at most `maxHops + 1` entries. A zone or absent key can end the
lookup with zero hops left. If an alias targets its own key or one already
visited, resolution reports `.cycle` with the repeated key and reads it only
once. The closing edge takes precedence over `.hopLimit`, which reports the
current alias when following it would exceed the bound. A cycle beyond that
bound remains undiscovered.

An absent entry gives `.unknownName` at the requested key and `.missingTarget`
after following an alias. These are observations of an open-world snapshot.
Adding entries can fill either absence and change the result for the same
request.

The trace lists the exact key and entry for every read in order, including the
terminal read on error. A terminal zone record is one dependency at this
interface, with its support and rows supplied together. The operation and hop
bound are fixed parts of the request. Cycle checks use the path already read.
The request and the recorded database reads supply all inputs to the query.

## Laws and verification

`query_matchesTrace` checks that each emitted read matches the source snapshot.
`query_eq_of_matchesTrace` says that replaying the same request against any
snapshot matching those reads yields the same result and ordered trace.
Matching an absent read requires that it stay absent. `query_eq_of_includedIn`
preserves the observation when adding entries to a snapshot if every trace
read was present.

`IncludedIn` orders snapshots by preservation of published entries.
`union_isLeastUpperBound` gives the least upper bound when the snapshots agree
on all jointly present entries. `compatible_of_common_upper` shows that a common
upper bound requires that agreement. Entry equality compares whole records and
alias targets. Replacing a record, including extending its support, is outside
this information order.

```sh
lake build --wfail +Silmaril.Numeric.TimeZone.Database.Thms +Silmaril.Numeric.TimeZone.Database.Tests
make check CHECK_TARGETS='+Silmaril.Numeric.TimeZone.Database.Thms +Silmaril.Numeric.TimeZone.Database.Tests'
```

The synthetic Lean fixtures check a transition gap, a three-way fold at
nanosecond precision through aliases, UTC support boundaries, missing keys,
completion of a missing target, cycle detection, and hop exhaustion. Format
ingestion, recurring rules, extrapolation, physical time scales, and runtime
clock APIs are separate from this query layer. The existing [TZif
profile](tzif.md) parses explicit transition blocks into schedules.
