# SQLite C-function source census and kernel slice benchmark

This benchmark covers the original vendored SQLite 3.54.1 C amalgamation at
[`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c).
The pin is 9,582,521 bytes with SHA-256
`0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.

## Reproduce the early census

Run the pinned Clang image with host networking. The command writes only the
receipt to the requested output directory. The approximately 738 MB native AST
is temporary and is not a repository fixture.

```sh
scripts/hdd-bench/sqlite-c-functions/run-census.sh /tmp/sqlite-c-census
```

The image is Debian trixie at
`sha256:bfc36aecdece0387418759dba474aa856c026ca8087da3606b41b90ab0509c99`
with Clang 19.1.7 package `1:19.1.7-3+b1`. The AST invocation is

```text
clang-19 --no-default-config --target=x86_64-unknown-linux-gnu -x c -std=c17
  -O2 -g0 -march=x86-64 -mtune=generic -ffile-prefix-map=/sqlite=.
  -frandom-seed=sqlite3 -Werror -Werror=date-time -DSQLITE_THREADSAFE=1 -fPIC
  -fsyntax-only -Xclang -ast-dump=json sqlite3.c
```

This follows [`tools/hdd-sqlite/build.sh`](../../tools/hdd-sqlite/build.sh)
through the source compile flags and macro. `-fsyntax-only` and the AST dump
replace object compilation and linking. The receipt records the complete
invocation and both the native and canonicalized AST hashes. Canonicalization
replaces Clang process-address IDs with encounter-order IDs, following the
existing DASL producer convention.

The census walks active AST nodes. It distinguishes function definitions by a
`CompoundStmt` body from function declarations. It distinguishes complete
struct and union records from forward records. It records all other top-level
declaration kinds and nested kinds separately. A selected row is top-level and
has a validated physical span for a function, struct definition, or union
definition.

Ranges are half-open `[begin.offset, end.offset + end.tokLen)`. The final token
length is used instead of a presumed line end. Every selected range is checked
against the original source bytes, including the named token and the boundary
bytes. A missing endpoint file is accepted only when the source bytes validate
the offset under the declaration's explicit source file. Header and implicit
nodes, macro or mixed spelling/expansion locations, missing or invalid spans,
and all uncertain overlaps are excluded from the selected scope. Macro and
spelling/expansion handling is exercised by a calibration translation unit
containing a UTF-8 comment, a macro expansion, a struct, and a function.

The active `SQLITE_THREADSAFE=1` configuration is one configuration. The AST
receipt is classification and location evidence only. It is not a semantic
oracle for the Lean proofs.

The first pinned run produced 526,936 AST nodes, of which 391,198 had valid
physical source spans. There were 1,611 function definitions, 380 function
declarations, 231 struct definitions, 186 struct forwards, 10 union definitions,
246 typedefs, 80 variables, and 15 enum forwards at top level. The selected
union of top-level function, struct, and union definition spans is 2,346,495
bytes, with 374 bytes of span overlap.

| class | count | sum | union | p50 | p90 | p99 | max | <512 | =512 | <4096 | =4096 | straddles 4096 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| function definitions | 1,611 | 2,156,120 | 2,156,120 | 517 | 2,957 | 12,646 | 72,961 | 797 | 4 | 1,500 | 0 | 379 |
| struct definitions | 231 | 189,612 | 189,524 | 406 | 1,838 | 7,537 | 17,341 | 136 | 0 | 225 | 0 | 48 |
| union definitions | 10 | 1,137 | 1,137 | 72 | 122 | 391 | 391 | 10 | 0 | 10 | 0 | 0 |
| selected union | 1,852 | 2,346,869 | 2,346,495 | 504 | 2,687 | 12,445 | 72,961 | 943 | 4 | 1,735 | 0 | 427 |

Quantiles use nearest-rank order statistics. The receipt also contains the full
top-level and nested classification counters and every selected span.

Each AST declaration row carries an inclusive `inner` subtree node count. The
count includes implicit nodes under that declaration. The translation unit is
counted once in the raw AST totals. Nested declaration subtrees overlap and are
reported as per-row metrics rather than summed into a translation-unit total.
The first raw dump was 737,693,746 bytes. The receipt records native and
canonical AST byte sizes and hashes separately.

The retained normalized preprocessor pass measured 2,818,913 bytes for
`clang -E -P` and 2,941,854 bytes for the line-marked `clang -E` buffer. `-P`
removes line markers. The line-marked buffer is used for provenance mapping.
Neither pass uses `-include`, `-imacros`, or a comment-preservation flag. The
invocations retain the pinned target, C17 mode, `SQLITE_THREADSAFE=1`, and
source compile warning flags. The preprocessed AST pass uses `-Wno-error`
because the preprocessed translation unit exposes 120 parentheses-equality
diagnostics. This warning handling is recorded in the receipt.

Declaration identity maps by stable AST class, name, and original source line
through `# line` provenance. The retained pass mapped 1,834 selected rows,
reported 0 ambiguous rows, and left 18 rows unmapped. Preprocessed declaration
lengths are kept in a separate distribution. No preprocessed offset is reused
as a raw-source offset. The compact sanitized explorer artifact contains
basenames, hashes, declaration identities, subtree counts, raw lengths, and
preprocessed mapping statuses without native dump bytes or machine paths. Its
schema is `silmaril.hdd.sqlite-c-functions.explorer-rows.v1`.

For the selected raw top-level definitions, inclusive subtree node counts have
these exact nearest-rank distributions. Function definitions have count 1,611,
sum 283,297, p50 77, p90 385, p99 1,465, and max 12,934. Struct definitions
have count 231, sum 3,023, p50 7, p90 25, p99 112, and max 280. Union
definitions have count 10, sum 54, p50 3, p90 4, p99 24, and max 24. The
selected total is count 1,852, sum 286,374, p50 62, p90 345, p99 1,409, and
max 12,934. These subtree counts are per declaration and overlap.

## Kernel proof staging

`prove.py` selects function definitions under explicit function and byte caps.
It emits scratch `SqliteCFunctions.lean` and
`SqliteCFunctionsProof.lean` modules outside the repository. The source is
read with `include_bytes`, converted by `kbytes_def ... of_include`, and read
through `KBytes.readLE`. Each emitted certificate is a normal Lean theorem
closed by `decide +kernel` against the exact `(length, packed little-endian
Nat)` value. Long functions receive true 4 KiB chunk certificates and record
their 4 KiB sector and 32 KiB leaf intersections. The shared layout is 4096 B
sectors, 32768 B leaves, and fanout 4, coordinated with task c64475bc.

```sh
python3 scripts/hdd-bench/sqlite-c-functions/prove.py \
  /tmp/sqlite-c-census/census.json /tmp/sqlite-c-proof \
  --source corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c \
  --max-functions 8 --max-bytes 131072 \
  --bench-config /tmp/sqlite-c-proof/bench.json
```

The default cap includes the longest logical function, `yy_reduce`, and stages
all additional eligible functions that fit. The generated source contains no
copied SQLite payload. A scratch compiled dependency manifest is the proof
receipt's module and `.olean` paths. If the long whole-span theorem exceeds a
run budget, the chunk certificates remain independently checkable and the
measurement reports the completed subset and its byte bound.

`measure.py` runs fresh import, first-proof, proof-import, reuse, and axiom
audit processes per proof batch. It records wall time, child user and system
CPU, peak RSS, batch size, distinct proved rows, union bytes, and decimal MB.

```sh
python3 scripts/hdd-bench/sqlite-c-functions/measure.py \
  /tmp/sqlite-c-proof/proof-manifest.json /tmp/sqlite-c-measurements \
  --batch-size 4 --samples 2
```

The generated `bench.json` is compatible with the existing HDD driver for a
matched 4096-byte sector run. The topology metadata stays at 32 KiB leaves and
fanout 4. The source benchmark uses only the vendored C file and does not
modify fixtures, tactics, the amalgamation benchmark, or checked-in generated
data.

## Retained shared-HDD timings

The shared generator at c64475bc was reproduced from commit
`273a551d632dc394bd6cd090158594908e056943`. Its verified store has BLAKE3
`20e340fb5262daf45e2793aa533dac9b9c877752f9c22409042d8fa73c0a3465`, 293
32 KiB leaves, 100 branch nodes, 4 KiB pages, and fanout 4. Store compilation
used 394 modules and four workers with one Lean thread per process. It took
69.095346519 seconds wall time, 218.59 seconds user CPU, 39.57 seconds system
CPU, and 677,412 KiB peak RSS in the pinned Lean 4.37.0-nightly container.

The representative HDD-backed exact slice run imported
`Generated.LeanHdd.Sqlite35401` and its compiled `Silmaril.Machine.HDD.Thms`
closure through one `LEAN_PATH`. Three source functions were checked with
`KBytes.leVal (tree.readRange offset length).toList = packedNat` using normal
`decide +kernel`. The rows were `sqlite3_thread_cleanup` at `[7045540,7045576)`,
`noopMutexEnd` at `[1321208,1321258)`, and `noopMutexInit` at
`[1321156,1321207)`. Their union is 137 bytes. Fresh import took 0.231236777
seconds wall, 0.14 user CPU, and 0.08 system CPU. The first proof took
0.235865721 seconds wall, 0.15 user CPU, and 0.08 system CPU. Reuse took
0.217761568 seconds wall, 0.15 user CPU, and 0.08 system CPU. Peak RSS was
677,412 KiB. This is the HDD-store reader measurement and is separate from
the direct `include_bytes` KBytes benchmark.

The largest source function is `yy_reduce` at `[6762430,6835391)` and 72,961
bytes. The retained scratch run generated 20 independent 4 KiB chunk
certificates covering that span. No theorem composed those chunks into one
whole-function equality, so the measured whole-function count is zero and the
chunk evidence is bounded coverage only. Exact inputs, toolchain, layout,
timing fields, and this limit are retained in
`/work/out/sqlite-c-functions-additional-metrics.json` under schema
`silmaril.hdd.sqlite-c-functions.additional-metrics.v1`.
