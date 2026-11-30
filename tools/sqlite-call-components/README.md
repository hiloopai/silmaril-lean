# SQLite call-graph component views

`generate.py` consumes `silmaril/call-graph/v1` DASL value JSON with Python 3.11+
and the standard library. It emits deterministic component values and a
boundary report. All results are relative to the input graph and its scope.
External behavior outside that scope, including callbacks, stays unassessed.

## Replay

The scoped Lean example runs the Python regressions, generates the mixed-cut
fixture through the standalone CLI and round-trips all 22 views with the
repository wire driver. Run it from the repository root using the pinned Lean
toolchain and Python 3.11 or newer.

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Dasl.SqliteCallComponents.Examples'
lake env lean -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Formats/Dasl/SqliteCallComponents/Examples.lean
```

The direct Lean command replays the fixture even when a previous Lake build is
cached. For a Python-only run, use the generator tests and replay script.

```sh
python3 -B -m unittest discover -s tools/sqlite-call-components -v
output="$(mktemp -d)/sqlite-components"
tools/sqlite-call-components/replay.sh "$output"
```

For the pinned ELF replay, build the exporter at commit
`f674aa9593cdab6888e04ee0816b26bf28f8545e` in a separate checkout using
`cargo build --locked --release` in `tools/sqlite-call-graph`. Pass its executable
to the replay script. The optional `WIRE=1` uses the repository's pinned Lake
and Lean toolchain. The inventory evidence adapter also requires GNU `readelf`.
[Exporter PR](https://github.com/hiloopai/silmaril-lean/pull/5497)

```sh
output="$(mktemp -d)/sqlite-components"
WIRE=1 tools/sqlite-call-components/replay.sh "$output" /path/to/sqlite-call-graph
```

The pinned x86-64 SQLite 3.54.1 artifact has SHA-256
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.
The replay renders the broad inventory, the scoped finite one-byte varint graph,
and the mixed-cut fixture. `ValueWire.lean` uses the bounded canonical DASL
writer for each `*.value.dasl`. The replay also checks value equality through
the repository's reader for the fixture and the finite graph. Pass `--verify`
after the Lean script path to read back large inventory values too.
[ELF build receipt](../../corpus/elf/sqlite/x86_64/receipt.json) ·
[Wire codec](../../Silmaril/Formats/Dasl/Wire/Canonical/Defs.lean) ·
[Varint scope](https://github.com/hiloopai/silmaril-lean/pull/5495)

## Graph input and evidence

```sh
tool=tools/sqlite-call-components/generate.py
python3 -B "$tool" graph.json --graph-id
python3 -B "$tool" graph.json --evidence evidence.json --with-slices --output views
```

The schema uses the existing provenance, node and site tuples. Node IDs are
unique, sites are keyed by `(caller, siteId)`, and every listed target resolves
to a node. The generator preserves the producer's target modes. For a finite
site the listed set is the stated set of targets, and a finite site with zero
targets appears in the coverage diagnostics. For an open site the list records
hints and any additional target remains possible. The generator rejects
duplicate nodes, sites and target IDs. It computes `graphId` as `sha256:` followed
by the SHA-256 of the compact UTF-8 JSON value, with node rows ordered by node
ID, site rows by caller and site ID, and target lists by target ID. Text is
encoded without ASCII-only escaping. The graph ID is scoped to this generator
and the wire codec encodes it as a text field. The checked graph interchange
requires ordered input. This generator also accepts permutations of unique
input rows and targets. [Checked graph interchange](https://github.com/hiloopai/silmaril-lean/pull/5499)

An optional evidence object has the required `graphId` and these optional fields.

| Field | Contents |
| --- | --- |
| `apiEntries` | `[[name, nodeId], ...]` for named declarations. Aliases may point to the same node. |
| `externalTargets` | `[[nodeId, kind], ...]` with kinds `plt` and `external`. These endpoint nodes stay outside ownership. |
| `instructionCounts` | `[[nodeId, count], ...]` for owned nodes with measured counts. |
| `provenance` | Description of the evidence source. |

With graph JSON alone, every graph node enters ownership and the report marks
API evidence as absent. Explicit `import` site rows still create obligations.
The inventory adapter checks the source ELF hash, graph and exporter inventory
identity, then joins visible defined `sqlite3_*` function declarations in ELF
`.dynsym` to graph region IDs by link-time address. These declarations identify
the binary's named API entries. The inventory counts decoded instructions per
region and identifies PLT regions and relocation symbol endpoints. Dynamic
resolution and interposition stay open.

## Ownership, ports and ranking

The hierarchy follows SQLite's architecture and groups candidate leaves by
the state a proof would have to model. Integer arithmetic, varints and byte
order come first. Tokenization and parsing sit under the front end. VDBE and
builtins sit under execution. B-tree, Pager and WAL sit under storage. VFS and
runtime allocation and locking sit under platform. Rules use labels, including
exporter aliases and compiler clone suffixes, as classification hints. Nodes
with no matching rule or competing rules go to `unclassified`. Membership and
ports use the original graph IDs throughout. Siblings partition their parent.
The optional `query-path` and `persistence-path` slices share B-tree and codec
members and have independent cuts and absent parent fields.
[SQLite architecture](https://www.sqlite.org/arch.html)

Each `*.value.json` contains one provisional component value.

```text
["silmaril/call-component/v1",
 [graphId, componentId, parentIdOrEmpty, memberNodeIds, exports, imports]]

exports = [[name, internalTarget, externalCallerOrEmpty, siteOrEmpty], ...]
imports = [[name, internalCaller, siteId, targetOrEmpty], ...]
```

- Absent parent, caller, site and target fields use DASL `null`, matching the
  Lean component codec and allowing empty string IDs. `api/<name>` export
  rows have absent caller and site fields. `export/<digest>`
  rows have the outside caller and site of a listed crossing into the view.
  The report presents named API entries and observed incoming ports in their
  own tables. An observed port records an input-graph observation, which can
  be an open site's static hint.
- `import/<digest>` rows retain the exact known target at a crossing site.
  The report gives the site kind, target mode, target kind and display label.
  `function` refers to an ordinary in-model node, including represented
  linker regions. `untyped-import` indicates an import target with no external
  role supplied. A plain function-to-PLT call retains `plt` target kind.
  Listed targets of graph `import` sites with both endpoints in the view
  appear under `localImportObligations` in the report.
- Every inside open site emits one `open-egress/<digest>` wildcard with an
  absent target, in addition to any listed crossing. Every outside open site
  appears in `report.json` under each nonempty view's `openIngress`, keyed
  by its original caller and site. The same site can provide a listed incoming
  port and a possible open ingress. Its unlisted target can be any member.
  The formal cut checker requires a named entry for each admitted member of
  an outside open site. Its coverage check on these views requires expanding
  the report's open ingress into per-target entry rows. The compact checker
  checks those sites through a detached companion and retains the original
  component bytes.
  [Lean component codec and original cut checker](https://github.com/hiloopai/silmaril-lean/pull/5500) ·
  [Compact checker replay](../sqlite-component-checker/README.md)
- Port digests hash compact JSON of `[caller, siteId, target]` for a known
  endpoint or `[caller, siteId]` for a wildcard. The role prefix and graph
  identity scope these names. Reordering input rows or reusing a port in a
  parent view preserves its name.

The generator checks coverage of the exact listed cuts, both open frontiers,
named API entries and disjoint ownership. Input-supplied external targets
may also be callers, as with PLT thunks. `boundaryInGraph` reports `open`,
`listed-interface`, `no-recorded-interface` or `empty`. The last two describe
only the supplied graph. The whole inventory marks even direct-destination
hints open under the exporter's model. The finite varint replay records one
B-tree-to-varint crossing under its near-CALL scope.

The candidate order is lexicographic over open-boundary status, outgoing open
sites, possible open ingress sites, known outgoing obligations, number of
import-name effect families, number of external import sites, missing
instruction counts, measured instructions, member count and component ID.
Empty views are emitted and omitted from the ranking. The effect counts
summarize external names such as file operations and threading. They leave
inline effects, indirect dispatch and runtime feasibility unassessed.
