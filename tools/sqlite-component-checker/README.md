# Check SQLite component bytes in Lean

This replay checks the original component wire files from the mixed fixture,
the scoped finite SQLite graph and the broad pinned SQLite inventory. It takes
a completed [generator replay](../sqlite-call-components/README.md) with
`WIRE=1`. The proof and tool require the component and graph APIs from the
stacked pull requests. [Generator #5498](https://github.com/hiloopai/silmaril-lean/pull/5498) ·
[Component checker #5500](https://github.com/hiloopai/silmaril-lean/pull/5500) ·
[Graph codec #5499](https://github.com/hiloopai/silmaril-lean/pull/5499)

```sh
output="$(mktemp -d)/sqlite-component-check"
tools/sqlite-component-checker/replay.sh /path/to/completed-generator-replay "$output"
make check CHECK_TARGETS='+Silmaril.Formats.Dasl.CallComponent.Compact.Thms +Silmaril.Formats.Dasl.CallComponent.Examples'
```

The driver parses the mixed, finite and inventory varint component files with
`Wire.parse?`. For the other inventory views it compares the supplied bytes
with the bounded canonical encoding of the accompanying value JSON.
`wireMatches_sound` proves that a match yields the same value under
`Wire.parse?`. The driver then invokes the same v1 document decoder for both
paths and checks the cut. A failed comparison rejects the file before the cut
check. The finite replay invokes the original `readChecked`. The mixed replay
also checks a legacy materialization of the varint view through
`readChecked`, alongside the original unexpanded bytes through `readCompact`.
[Wire and cut theorems](../../Silmaril/Formats/Dasl/CallComponent/Compact/Thms.lean)

## Open ingress companion

The compact checker keeps the v1 component and the names carried by its exact
entries and imports. A detached DASL value supplies one named wildcard per
outside open caller and site for each nonempty view.

```text
["silmaril/call-component/open-ingress/v1",
 [graphId, componentId, [[name, outsideCaller, siteId], ...]]]
```

The replay supplies the companion as DASL value JSON. `readCompact` checks its
schema and both IDs. The cut checker independently projects listed crossings,
inside open imports and outside open sites from the decoded graph. It compares
those keys with the named ports and requires listed entries even when a
wildcard has the same site. `wildcard_covers` proves that each wildcard
identifies an outside site that admits the given member. The ingress theorem
recovers an exact entry or the wildcard at the admitted event's site.
[Compact cut theorems](../../Silmaril/Semantics/CallComponent/Compact/Thms.lean)

The replay rejects a missing wildcard, an extra wildcard at a finite site,
duplicate wildcard keys, a missing listed entry from an open site, a companion
for a different component, modified component bytes, and a graph whose label
was changed. The legacy check also rejects the unexpanded mixed fixture.

## Graph adapter and identity

The preparer normalizes input with the same row ordering and JSON spelling as
the generator. Lean runs the checked graph decoder, re-renders the entire
typed graph, checks byte equality with the normalized input and computes the
SHA-256 using `sha256sum`. This hashes provenance and labels as well as node
IDs, kinds, sites, modes and listed targets. `projectGraph_admits_iff` compares
resolved call admission on both sides of the adapter, including the site kind
and unconstrained open mode. The label-change test keeps the same semantic cut
and changes the independently computed graph ID. The ID identifies the supplied
normalized graph document. Executable coverage, ELF byte binding and CAS
binding require separate evidence.

## Pinned inventory measurements

The inventory carries 1,972 graph nodes and 12,324 open sites. The preparer
reports JSON and wire sizes and computes the additional entry count the legacy
checker would require. It subtracts already listed incoming ports from the
product of member count and outside open sites. Across all 22 inventory views,
223,026 wildcard rows represent 26,346,635 additional per-target entries.

| View | Members | Wildcard sites | Additional legacy rows |
| --- | ---: | ---: | ---: |
| SQLite | 1,619 | 351 | 568,269 |
| Varint | 3 | 12,323 | 36,936 |
| Unclassified | 975 | 5,985 | 5,834,019 |

All cuts remain relative to their input scope and inventory.
