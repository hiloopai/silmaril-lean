# Call graph for a preprocessed C translation unit

The exporter inventories function definitions and call expressions in one
captured C translation unit. The SQLite replay uses the library amalgamation
and compares three releases under two configurations. The [source
atlas](https://github.com/hiloopai/silmaril-lean/pull/5404) informed the use of
Clang declaration identity, conservative callee resolution and amalgamation
sections.

## Capture and export

Install Python 3.11 or newer, Clang 19, the matching Python CIndex bindings
and C development headers. On Debian 13, install
`clang-19 python3-clang-19 libc6-dev`. Run from the repository root so that the
compiler emits repository-relative source paths.

```sh
out=$(mktemp -d)
tool=tools/c-call-graph/export.py
source=corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c
python3 -B "$tool" capture "$source" "$out/capture" \
  --flag=-O2 --flag=-fPIC --flag=-DSQLITE_THREADSAFE=1 --amalgamation-sections
python3 -B "$tool" export "$out/capture" "$out/graph" \
  --source 'corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3\.c' \
  --presets tools/c-call-graph/presets/sqlite.json
```

- `capture/` contains the exact `translation-unit.i`, the final macro
  environment from `-dM`, the ordered `-dD` macro directive history with source
  lines, and a receipt. The receipt records compiler version and executable
  SHA-256, target, language standard, ordered flags, fixed time and locale
  inputs, output hashes, visible include paths and available file hashes.
  Run capture on a stable source and header tree. The preprocessor line
  markers record logical source paths and lines. The macro history and final
  environment describe the capture configuration. Recovering token-level
  macro expansion and spelling locations requires additional provenance.
- `graph.value.json` is the ordered [DASL v1 value](https://github.com/hiloopai/silmaril-lean/pull/5499).
  Its artifact digest identifies the exact `.i` bytes. Its model ID binds the
  parser identity, parser configuration and edge policy. Its scope ID binds
  the filter configuration and the selected definitions.
- `graph.evidence.json` joins the capture, diagnostics, definition inventory,
  selected call sites and excluded ingress observations by graph coordinates.
  A definition ID has the form `fn:<16-hex-byte-offset>`. A declaration-only
  node uses `decl:<16-hex-byte-offset>` or `implicit:<link-name>` when Clang has
  no source coordinate. A site is keyed by `(caller, id)` with
  `id = call:<16-hex-byte-offset>:<8-hex-ordinal>`. Offsets are zero-based
  within the `.i`, with an AST visit ordinal for calls sharing a location.
  Locations carry one-based `.i` lines and columns and the line-marker
  source path and line. Use `(input source SHA-256, path, source line, symbol)`
  for source joins, and `link_name` plus build provenance to propose ELF joins.
  A logical path introduced by `#line` may have no matching input hash.
  The `.i` columns are positions in expanded text.
- `components.evidence.json` gives [the component generator](https://github.com/hiloopai/silmaril-lean/pull/5498)
  its graph ID, named C-linkage entries and boundary target roles. The ID
  hashes compact UTF-8 JSON with sorted graph rows, as in that generator.
  External linkage supplies source API candidates. ELF visibility and
  compiler clone or inlining effects require binary evidence.
- `cuts.json` contains overlapping views and named ports. Selected
  definitions belong to the built-in `scope` view. The presets add
  architecture, proof and topology views. A named API port has
  `api/<symbol>`. A listed crossing has `import/<hash>` or `export/<hash>`
  with exact caller, site and target. Every open site inside a view has an
  `open-egress/<hash>` with a null target, in addition to any listed crossing.
  Outside open sites have possible `open-ingress/<hash>` records. Calls into
  the scope from excluded definitions and unresolved indirect calls in
  excluded definitions are recorded separately as `excludedIngress` and
  `excludedOpenIngress`. These use evidence coordinates outside the graph.
  Port hashes bind the role-specific coordinate tuple within the graph.
- `summary.json` records counts and graph identity for the selected scope.
  `graph.value.dasl` is emitted when a compatible bridge is supplied.

## Interfaces and model

The two CLI stages can run separately. Export checks all three captured file
hashes and parses the stored `.i` with libclang in `cpp-output` mode. It keeps
Clang's target and language standard from the receipt. Use `--parse-flag`
at capture for additional type-system or ABI flags needed by the parser.
Preprocessor flags are explicit `--flag` arguments. The exporter rejects
parse errors and records warnings. Trusted driver flags and compiler inputs
are required.

The Python entry points are `capture.capture`, `export.produce` and
`graph.export`. The parser accepts captured bytes and the receipt and returns
an `Inventory` of functions, call sites, parser identity and diagnostics.
Graph projection accepts a function predicate, a call policy and an effect
summary callback. See [model.py](model.py) for the records and signatures.

- Function filtering is independent of parser discovery and edge policy.
  `--source` and `--include` each accept repeated full-match regular
  expressions. Each specified group must match. `--exclude` rejects any
  matching symbol. All definitions remain in the inventory. An excluded
  definition reached by a selected caller remains a boundary graph node.
- Callee resolution inspects the call's callee operand. A function
  declaration reached through parentheses, implicit single-child wrappers or
  unary address and dereference maps to its canonical declaration and any
  discovered definition. A function pointer, member, conditional designator,
  explicit cast or returned callback stays open. The call in the callee
  expression or an argument still gets its own row. With `resolved-direct`,
  a resolved call to a selected definition is finite. Declaration-only
  calls are open imports. Calls to excluded definitions are open with a
  listed hint. With `open-direct`, resolved calls keep their hint and stay
  open too.
- The `syntax` effect policy records pointer parameters, references to
  nonlocal or static objects, inline assembly and call categories.
  Name-based hypotheses carry the callee and site. Runtime effects are
  explicitly unknown and the proof list is empty. The `unknown` policy emits
  only the unknown status. View selectors use `symbol`, `source`,
  `section`, `linkage`, `observed` or `hypothesis` as full-match regexes,
  and `minFanOut` as a minimum distinct listed callee count. Each cut
  conjunctively applies its selectors. Section selectors use the
  amalgamation's embedded source-section markers.

The source model covers Clang `CallExpr` descendants of selected function
definitions. Calls can be syntactically present in dead or unevaluated
expressions. Finite rows describe the named designator in that syntax model.
Machine-level call coverage, reachability and effect refinement require their
own evidence. See the [ELF graph model](https://github.com/hiloopai/silmaril-lean/pull/5497)
for the separate machine coordinates and obligations.

## SQLite replay

Both profiles use x86-64 Linux, GNU C11, `-O2 -fPIC` and
`-DSQLITE_THREADSAFE=1`. The `fts5-rtree` profile adds
`-DSQLITE_ENABLE_FTS5 -DSQLITE_ENABLE_RTREE`. Definitions in the amalgamation
are in scope and system-header implementations are explicit boundaries.
Release selection, official archive provenance and source pins are in the
[historical package](../../corpus/sqlite-source/README.md) and
[3.54.1 manifest](../../corpus/sqlite/package.toml).

```sh
python3 -B -m unittest discover -s tools/c-call-graph -v
out=$(mktemp -d)
python3 -B tools/c-call-graph/replay.py "$out/first"
python3 -B tools/c-call-graph/replay.py "$out/second"
diff -qr "$out/first" "$out/second"
```

The replays write `measurements.json` and preserve the six capture and graph
directories. Use `--version` and `--profile` for a smaller run. Byte equality
assumes the same compiler, header bytes and path spellings. The reference
measurements used Debian 13 x86-64, Clang and libclang 19.1.7 (Debian 3+b1),
glibc headers 2.41-12+deb13u5 and Python 3.13.5.

| SQLite | Profile | Definitions | Sites | Finite | Open | Indirect |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 3.22.0 | baseline | 1,970 | 9,713 | 9,008 | 705 | 232 |
| 3.22.0 | fts5-rtree | 2,589 | 12,465 | 11,379 | 1,086 | 308 |
| 3.40.1 | baseline | 2,400 | 12,411 | 11,533 | 878 | 258 |
| 3.40.1 | fts5-rtree | 3,022 | 15,136 | 13,873 | 1,263 | 338 |
| 3.54.1 | baseline | 2,635 | 13,855 | 12,844 | 1,011 | 269 |
| 3.54.1 | fts5-rtree | 3,340 | 17,101 | 15,664 | 1,437 | 362 |

The 3.54.1 baseline B-tree view has 204 definitions. Its byte-codec view has
seven. The proof view for indirect call sites has 201 definitions and the
topology view has 64 functions with at least 20 distinct listed targets.
The replay also queries finite B-tree calls to `sqlite3GetVarint` and retains
their coordinates. Both profiles show the same callers within each release.

| SQLite | `btreeParseCellPtrNoPayload` call line | Second B-tree caller |
| --- | ---: | --- |
| 3.22.0 | 61,537 | `sqlite3BtreeMovetoUnpacked` |
| 3.40.1 | 69,328 | `sqlite3BtreeTableMoveto` |
| 3.54.1 | 74,007 | — |

The common caller and target names also identify the pair in the separate
3.54.1 GCC corpus ELF sample at link-time call address `0x117ba`. The match
pairs symbols across source and machine artifacts for review. The source
capture uses Clang preprocessing. [Scoped machine sample](https://github.com/hiloopai/silmaril-lean/pull/5497)

## Canonical DASL and components

Build the repository bridge's graph definitions with the pinned Lean toolchain
and pass `--bridge scripts/dasl-call-graph` to `export.py export` or `replay.py`.
The exporter invokes the bridge's `encode` and `verify` commands from its
checkout. Each export is verified against the full decoded graph value,
including its provenance. SQLite-scale wire checks may take several minutes
per graph. [Checked bridge](../../docs/dasl-call-graph.md)

```sh
lake build --wfail +Silmaril.Formats.Dasl.CallGraph.Defs
python3 -B tools/c-call-graph/replay.py "$out/wire" --bridge scripts/dasl-call-graph
```

The component adapter consumes the graph and its companion evidence without
transformation. These are candidate inputs for the component producer's
classification and boundary diagnostics.
[Component producer](https://github.com/hiloopai/silmaril-lean/pull/5498)

```sh
g="$out/first/3.54.1/baseline/graph"
python3 -B tools/sqlite-call-components/generate.py \
  "$g/graph.value.json" --evidence "$g/components.evidence.json" \
  --with-slices --output "$out/components"
```
