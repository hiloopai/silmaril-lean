# Stock JSON and JSONL baseline

The code under test is [Silmaril main at `320420634470801a691a1a6ebd938e22324c15b3`](https://github.com/hiloopai/silmaril-lean/commit/320420634470801a691a1a6ebd938e22324c15b3).
The harness uses the stock inline `json_data` command, the stock JSONL
emitter and concordance, and their existing consumer interfaces.
[Inline declarations](https://github.com/hiloopai/silmaril-lean/pull/6885) ·
[Checked raw paths](https://github.com/hiloopai/silmaril-lean/pull/6898) ·
[JSONL emitter](https://github.com/hiloopai/silmaril-lean/pull/6907)

[results.csv](results.csv) gives wall seconds, peak RSS in KiB, process status,
and guards by phase. [artifacts.csv](artifacts.csv) gives exact input digests,
page caps, and sizes in bytes by artifact kind. Both tables report single runs.

| Stock JSONL input | Lake-confirmed pages | Emit (s) | Build page 0 (s) | Remaining pages (s) | Concordance (s) | Public olean B | Private olean B |
|---|---:|---:|---:|---:|---:|---:|---:|
| 5,208 B, 372 mixed rows | 24 / 24 | 3.08 | 1.67 | 34.50 | 5.30 | 6,847,992 | 14,838,384 |
| 8,192 B, 1,024 arrays `[1,"x"]` | 128 / 128 | 2.68 | 0.96 | 180.10 + 12.19 resume | 51.00 | 21,375,544 | 42,734,720 |
| 64 KiB, 1,024 strings of 61 ASCII units | 16 / 16 | 3.88 | 34.22 | 155.35 | 73.79 | 36,065,024 | 102,944,768 |
| 1 MiB, 16,384 strings of 61 ASCII units | 31 / 256 | 5.58 | 76.97 | 420.07 guard | — | 61,915,112 partial | 177,370,328 partial |

The 128-page run resumed after Lake had confirmed 121 pages. At 1 MiB, the
index, first-page import and decode fact passed. The timeout left 33 public
page files, of which Lake reported 31 as built. The 1 MiB all-pages attempt
reached about 3.85 GiB of sampled RSS in one Lean process. That sample covers
part of the attempt. The tool reads the whole source in both the emitter
and the concordance capture. The 123,580,824 public bytes cited in #6907
were measured on a different 1,791-byte input before its proof-visibility cleanup.

For one-row JSONL with a byte cap equal to the line length including LF,
24 ascending integers built and 25 hit the row-proof recursion limit.
An ASCII string of 66 units built and 67 hit the same limit. For inline
JSON, 16,384 ascending integers built and traversed. The 32,768- and
65,536-integer cases parsed and then hit the LCNF heartbeat limit. Both
1 MiB inline-array phases reached their wall guards.

## Replay

Use x86-64 Linux with Git, Bash, GNU time, GNU coreutils, util-linux, and
Python 3.11 or newer. Use Lean `nightly-2026-11-05` at
`67dafde474fbaf278d6d7f822068549bf6e532fa` and its matching Lake. The producer
documentation includes the [checksum-verified Lean archive and Clang package
pins](../dasl-producers/README.md#toolchain).

From the checkout containing this tool, create a separate detached stock
checkout and build its imports once. The original cold prerequisite run
took 126.08 s and 2,102,740 KiB peak RSS.

```sh
tools="$PWD/tools/dasl-json-stock-baseline"
scratch=$(mktemp -d)
stock="$scratch/stock"
git worktree add --detach "$stock" 320420634470801a691a1a6ebd938e22324c15b3
bash "$tools/prepare.sh" "$stock"

python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" \
  inline_array_1024 ndjson_mixed_5k ndjson_wide_array_24 ndjson_wide_array_25 \
  ndjson_wide_string_66 ndjson_wide_string_67

python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" ndjson_many
taskset -c 2-9 python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" ndjson_64kib
taskset -c 13-17 python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" ndjson_1024kib
```

Each case uses a fresh output directory. All synthetic table rows can be
selected by case name. The scratch output records the exact command, working
directory, import path, input identity, process result, artifact sizes and
diagnostics. Keep scratch outside the worktrees. `ndjson_many` runs one
incremental retry after a wall guard on the remaining pages.

### Native Clang AST

The small input is the checked-in native AST at producer revision
[`d25f8ec0e0b829835aa52c8d7d97a04754135a74`](https://github.com/hiloopai/silmaril-lean/pull/6986).
The MiB input uses the same recipe with 12 C copies. This keeps the
follow-up bounded while yielding more than 1 MiB of raw JSON. Use the
native `clang-ast.json` bytes, including whitespace and Clang IDs. A new
process can emit different native IDs. Preserve one generated file and share
it by SHA-256 when comparing runs. The optional stable-ID output is a
separate producer artifact.

```sh
producer=d25f8ec0e0b829835aa52c8d7d97a04754135a74
git worktree add --detach "$scratch/producer" "$producer"
timeout -k 5s 30s python3 -B "$scratch/producer/tools/dasl-producers/produce.py" \
  ast "$scratch/clang" --copies 12 --stable-ids

taskset -c 12 python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" \
  --producer-head "$producer" --ast "$scratch/producer/tools/dasl-producers/fixtures/clang-ast.json" clang_small
taskset -c 11 python3 -B "$tools/replay.py" --stock "$stock" --out "$scratch/runs" \
  --producer-head "$producer" --ast "$scratch/clang/clang-ast.json" clang_mib
```

Both inline builds request `/kind` as `TranslationUnitDecl` and
`/inner/10/inner/2/inner/3/kind` as `ReturnStmt`. The native small AST has
100,271 bytes and 4,797 events. Its parse-and-scan took 3.99 s and the
inline build took 6.48 s with 2,171,104 KiB peak RSS. A fresh consumer passed
import, one and two imported path facts, and a full event count. The MiB
case has 1,173,315 bytes and 54,528 events. Both MiB phases reached the
180 s wall guard, with 2,201,712 KiB peak RSS for parse-and-scan and
2,288,388 KiB for the inline build. The build produced no oleans.
The CSV records the native hashes. The measured large generation's stable-ID companion has digest
`ca62bdb53f526d45e1fb816112bb886d66e676dc75e3ba0b4433b222f5d9b68f`.

## Comparing with another implementation

- Use the same exact input bytes, SHA-256, JSON profile, page caps, and
  selected paths. For native Clang, share the generated native file across
  runs. Record the producer recipe commit separately from each commit under
  test. The JSONL stock emitter retains ordered duplicate members. The
  inline `json_data` frontend requires distinct decoded keys.
- Use the same Lean and Lake binaries, dependency pins, stock 512 recursion
  depth and 200,000 heartbeats. Rebuild only the fixture and its consumers
  from a fresh output directory against prebuilt imports. Match the emitted
  artifact set, including public, private, and server oleans, IR, ilean and
  C source where produced. Match module names and resolved input paths for
  byte-level artifact comparisons. The JSONL index embeds the source path.
- Match host, affinity, worker count, guard, and cache state. The original
  sandbox had 18 AMD vCPUs (family 26, model 2) and a cgroup memory cap of
  352,928,923,648 B. The native Clang follow-up used a separate 18-vCPU
  AMD allocation (family 25, model 17) with a 726,299,676,672 B cap. The harness defaults to one Lean thread, eight for
  64 KiB JSONL and five for 1 MiB JSONL. The original scale runs used
  affinities 2–9 and 13–17 respectively. The native Clang runs used CPUs 12
  and 11 respectively. Choose equivalent available CPUs on another host.
- Keep the timed boundaries separate. Inline parse-and-scan uses `Json.parse?`
  followed by event counting. Inline ingest-and-build includes declaration
  generation, path proof checking, and serialization. JSONL times emission,
  first-page build, index build, remaining pages, and concordance separately.
  A fresh process measures imports, the existing path and decode facts,
  and traversal. Runtime traversals count AST events or check the byte
  count and sum. Concordance independently checks ordered byte equality.
- Report partial output and censoring. The harness uses 150 s per consumer,
  180 s per routine producer phase and 420 s per JSONL scale producer phase,
  with a 2 GiB file cap, 12 GiB per-case disk check and 16 GiB free-disk
  reserve. Peak RSS includes shared mappings and tracks the process and
  waited descendants. It does not sum parallel workers. The milestone used
  GNU time, which left peak RSS blank for some terminated runs. The replay
  uses Linux `wait4` and returns the underlying process status on a guard.
  The outcome column distinguishes guards from Lean errors.
