# Local JSONL page source emitter

The emitter uses the [multipart JSONL planner and page schema](multipart-jsonl.md).
It plans the original bytes, slices each group at the planned wire offsets, and
calls the existing JSONL parser with the group's absolute item and byte origins.
It renders the bytes and AST constructors as named Lean definitions. Each row
checks its JSON value against the existing JsonWire parser. A checked LF framing
lemma composes those rows into the original `Jsonl.Page.decoded` equality.

## Generate a tree

From the repository root, build the shared imports and run the emitter against a
local file. Give the output directory a new name under an existing parent.

```sh
lake build --wfail +Silmaril.Formats.Multipart.Jsonl.Concordance.Thms \
  +Silmaril.Formats.Multipart.Jsonl.Concordance.Capture
output="$(mktemp -d)/generated"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tools/multipart-jsonl/MultipartJsonlEmit.lean \
  examples/multipart-jsonl/source.jsonl "$output" Demo 2 12
```

The last three arguments are a label of 1–64 ASCII letters or digits, a positive
item cap and a positive wire-byte cap. The tool prefixes the label with `Jsonl`.
It uses zero-based page ordinals to name modules, so this invocation writes
`JsonlDemo.Page0` and `JsonlDemo.Page1`, alongside `JsonlDemo.Index`,
`JsonlDemo.Concordance` and `lakefile.toml`. Use distinct labels when importing
several generated trees in one environment.

- **Page modules** export literal wire chunks of at most 32 bytes and reducible
  `Jsonl.Page` values. Named binary joins compose bytes, records, length proofs
  and decode proofs under the normal Lean recursion and heartbeat settings.
  The row and join proofs are private. The page exports its checked fields with
  opaque proof terms. Row equality tries kernel reflexivity before `cbv` so
  rows that reduce directly can use a smaller proof.
  The wire includes all CR, LF and UTF-8 bytes. The record text spans are absolute
  and exclude LF. The AST constructors preserve exact decimals, UTF-16 units and
  ordered duplicate object members.
- **Index** exports the `silmaril.multipart/1` manifest with the resolved input
  path, byte count, bounds, parser and format identities, and ordered group
  addresses. The manifest uses the named list `manifestGroups`, built by binary
  joins. The optional digest field is empty. Index imports only the manifest schema.
- **Concordance** imports the pages and index. Its elaborator reads the tracked
  input once, then binds named source slices with literal bytes and absolute
  origins. The generated Lake config tracks that path as a binary `input_file`
  in this library's `needs`. It also checks the actual EOF size against the
  manifest separately from the generator's proposed cuts.

## Checked contract

Each `pageN_covers` checks exact byte equality for the page's declared span.
`Covers.append` joins consecutive intervals at a shared endpoint, preserving
their lengths and equality. The final `sourceCoverage` joins all pages from
offset zero to the captured EOF. `sourceBytes_eq` now gives equality to
`pageBytes`, the named concatenation of the page wires. `sourceLength_eq`
still gives the length of `sourceBytes` against the manifest. The source
elaborator is the host I/O boundary. Lean checks equality against the bytes
read at elaboration, and Lake checks the input dependency when rebuilding.

The emitter uses the greedy planner to choose the groups. Concordance checks
the page bounds, each nonfinal LF boundary, and the parser convention.
Each `pageN_ref` checks an index entry against its imported page and module
name. Binary joins compose those checks into `manifestGroups_eq`, which ties
the actual `manifest.groups` to the ordered list of checked pages exactly once.
`manifestGroups_contiguous` certifies that group ordinals and item ranges start
at zero and have matching endpoints between pages. Its singleton proof checks
that each page is nonempty, and the page's record-count proof sets the length of
that page's item range. Greedy maximality remains a producer property.

The emitter reads the whole input and validates the plan and every page before
creating the output directory. An oversized row is reported by its zero-based
ordinal and wire length including LF, when present. Content errors report the
item and its absolute half-open text range. An empty file emits an index and
concordance for zero pages. The tool performs local reads and exclusive creation
of the specified output tree. Use a fresh output directory to regenerate after a
change. A file edit causes Lake to check concordance again. Regeneration is a
separate CLI step.

With the same resolved input path, bytes, label and bounds, generated file
contents are identical across output locations. Concordance refers to that
resolved path. Regenerate after moving the input or to bind concordance to a
different file.

## Check generated modules

The generated Lake targets are `Pages` and `Concordance`. The replay builds with
the pinned toolchain and the shared imports already built above. To use the
generated Lake file directly with the same prebuilt imports, link the shared
library outputs into the new workspace. Run these commands from the repository
root with Bash.

```bash
lib="$output/.lake/build/lib/lean"
mkdir -p "$lib"
ln -s "$PWD/.lake/build/lib/lean/Silmaril" "$lib/Silmaril"
IFS=: read -r -a lean_paths <<< "$(lake env printenv LEAN_PATH)"
for path in "${lean_paths[@]}"; do
  [[ -d "$path" && "$path" != "$PWD/.lake/build/lib/lean" ]] || continue
  for entry in "$path"/*; do
    link="$lib/${entry##*/}"
    if [[ -e "$entry" && ! -e "$link" && ! -L "$link" ]]; then
      ln -s "$entry" "$link"
    fi
  done
done
cp lean-toolchain "$output/"
lake -d "$output" build --wfail --no-cache +JsonlDemo.Page0
lake -d "$output" build --wfail --no-cache Pages Concordance
```

In a consumer module, `import JsonlDemo.Page0` is enough to use
`JsonlDemo.Page0.page.tokens`. Use the pinned shared build throughout a replay.
The emitted pages use the path-independent page API, so they can also be imported
in a Lake project with Silmaril as a dependency.

The maintained check and the optional multi-size report run the actual emitter
and compile its outputs in fresh Lake workspaces.

```sh
make multipart-jsonl-check
python3 -I scripts/multipart-jsonl/check-emitter.py --report /tmp/jsonl-emitter.json
```

The report measures 4, 32 and 128 rows with fixed caps of 2 items and 44 wire
bytes, plus a 128-row input with caps of 64 items and 512 wire bytes. One
workspace builds an exact two-record readback through a single page import.
A second builds index alone, then all pages, then concordance. Separate
`#reduce` runs measure the selected token lookup and the lookup plus the
captured size and an eight-byte prefix through the concordance import. Timings
include startup and imports, using one Lean thread and prebuilt shared imports.
The reported bytes are public `.olean` files. On the four-row corpus the check
edits a decimal in place, truncates the source and appends a byte in separate
rebuilds. It then emits from the edited input, builds again, and checks the
new decimal and exact source correspondence. Each fixture at the stock page caps
also rebuilds after index-only edits that remove, add, reorder or change
entries. The index still compiles independently, and concordance rejects each
edit while leaving the pages intact.

Generation and source capture each read the entire input into memory. Emitted
and captured data, local byte comparisons, and the number of proof nodes grow
with the input. The default-budget global proof composes named facts. Each JSON
row still needs a local exact parser reduction, so individual wide or deeply
nested values can exceed Lean's budget even inside a valid group. The measured
fixtures cover 1,791 source bytes and up to 64 records per page. When a row uses
`cbv`, its reduction can still enlarge the build artifacts. The CLI is a
small-input pilot.
