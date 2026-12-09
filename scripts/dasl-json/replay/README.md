# Replay DASL JSON and NDJSON measurements

See the [measured results](RESULTS.md) for the pinned captures, matched MiB
profiles, and guarded Clang ladder.

Run from the repository root on Linux with the checkout's `lean-toolchain`
and `lake-manifest.json`, Python 3.11 or later, GNU `time`, and GNU `timeout`.
The importer tested in the original run landed at
[`6fde4bf221`](https://github.com/hiloopai/silmaril-lean/commit/6fde4bf221b602b993a5e1e883b61b8030ad614b).
The replay records the checkout commit, Lean version, dependency lock hash,
input fingerprint, per-phase commands and outcomes in `report.json`. Use a new
output directory outside the checkout for each run.

```sh
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-mixed --case mixed
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-wide --case wide --count 4200 --seconds 900
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-many --case many --count 4200 --seconds 900
```

The first invocation supplies a cheap mixed input and the same observation
phases. The wide case emits reverse-ordered keys and a late nested array. The
many case emits one array per line and selects a nested value in its final
row. With `--count 4200` they reproduce the original source bytes exactly.

| Case | Bytes | SHA-256 |
| --- | ---: | --- |
| `wide` | 1,125,642 | `d6ef62011cc72a244dca1fb0cc603d55854a32902002b00925018adc61545d6b` |
| `many` | 1,183,290 | `37e2dce7054f141e3701d74413ce87adfda4644ccf4736704b77d69f8dca3c16` |

## Phases and comparisons

- `scan-control` reads the source and runs the importer's scanner. It measures
  parsing of layout hints. The following build checks the separate semantic
  and byte judgments in Lean's kernel.
- `ingest-kernel-build` runs the file command and writes the module. The phase
  marker distinguishes reaching the import command, completing it, and
  producing artifacts. Public and private artifact sizes and fingerprints
  are recorded separately.
- `import-only`, `one-path`, and `few-paths` start fresh Lean processes with
  the public dataset `.olean` only. Library imports are prebuilt and the OS
  cache is left alone. Separate timings include startup and imports.
- `kernel-full-traversal` imports the private body and asks `rfl` to check the
  total node count. This deliberately forces the root. `runtime-full-traversal`
  probes `#eval` on the captured root. A recursion limit, timeout, or missing
  executable body appears in its own phase log and exit status.
- `stock-runtime` runs the pinned toolchain's `Lean.Json` parser on the same
  bytes and observes the shared scalar paths, then counts all nodes. It
  reports read, parse, path and traversal times separately. Stock runtime
  parsing has different number spelling and duplicate semantics, and provides
  no kernel source certificate. `stock-kernel-path` independently tries an
  `rfl` proof for the stock decoder with the exact source literal. It is
  attempted up to 2 MiB, and a failed tactic or guard is reported directly.

The process measurements include startup and peak RSS. The budget options
keep stock heartbeat and recursion limits, use one Lean worker, and bound
wall time and memory. Compare timings using the recorded source fingerprints
and observation phases.

Add `--profile` to record Lean's cumulative timings in `ingest-kernel-build.log`.
The DASL entries cover reading, scanning and planning, and declaration
emission. Lean reports exclusive times, so `type checking` is separate from
emission, and `.olean serialization` is separate from both. The generated
dataset declares noncomputable data and has no native compilation phase.

## Native Clang AST ladder

Install the pinned packages and check the target as described in the
[producer recipe](../../../tools/dasl-producers/README.md). The small case uses
its checked-in raw sample. The other cases invoke the same producer with
12, 64 or 512 copies and ingest the verbatim native AST. Clang IDs include
process addresses, so each run records the actual raw input fingerprint.

```sh
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-clang-small --case clang-small --seconds 240
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-clang-mib --case clang-12 --seconds 900
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-clang-mid --case clang-64 --seconds 180
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-clang-large --case clang-512 --seconds 120
```

A guard or compiler rejection leaves its report and completed phases in the
output directory. A successful DASL import certifies the captured bytes under
its profile. The producer's correctness is a separate claim. Large generated
inputs, Lean outputs and logs belong in a scratch or output directory.
