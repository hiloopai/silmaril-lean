# Lean HDD tiny-file benchmark A

This benchmark measures the existing `Silmaril.Machine.HDD.File` readers on
small logical files. It is a direct user benchmark and is independent of the
ELF and SQLite leaf-layout benchmarks. Generated stores, Lean adapters, and
`.olean` files are scratch outputs and are never checked in.

## Scope

The first bounded pair is one deterministic synthetic file of exactly 512
bytes and one deterministic synthetic file of exactly 4,096 bytes. The full
run adds two real files selected from the verified SQLite 3.54.1 Fossil source
archive. They are 502 bytes (`ext/jni/src/org/sqlite/jni/annotation/package-info.java`)
and 4,087 bytes (`ext/rtree/rtreeH.test`). The archive is pinned by SHA-256
`387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b` and
`manifest.uuid` is checked against source ID
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.

Each logical file is generated twice with physical pages of 512 and 4,096
bytes. The bytes, offsets, and lengths are identical between page layouts.
The matrix uses byte reads and ranges of widths 1, 8, 64, and 512, including
aligned and unaligned full-file ranges when the file permits them, EOF empty,
clipped, and padded reads, and offsets that can cross a physical page boundary.

## Reproduce

Run from the repository root with Python 3.11 or later and the pinned Lean
toolchain available through `lake`.

```sh
python3 scripts/hdd-bench/tiny-files/bench.py \
  --output /tmp/silmaril-hdd-tiny-files-A --samples 1
```

The bounded synthetic pair alone uses `--synthetic-only`.

```sh
python3 scripts/hdd-bench/tiny-files/bench.py \
  --synthetic-only --output /tmp/silmaril-hdd-tiny-files-A --samples 1
```

The script records exact commands and source hashes in `run.json`, one JSON
object per measured process in `measurements.jsonl`, and durable first-check
rows in `case-results.jsonl`. Each case row includes logical file, page size,
operation, width, edge classification, offset, expected Nat, byte count, CPU,
wall, and RSS. It invokes the generator
from [tools/lean-hdd/lean_hdd.py](../../tools/lean-hdd/lean_hdd.py) and verifies
the archive before selecting real files. The output directory is required to be
new.

The first bounded pair can be run without the archive download by using a local
archive path and selecting the generated output rows for `synthetic-512` and
`synthetic-4096`. The default run includes the pair and the two verified real
files.

## Process phases and measurements

Each Lean invocation passes `-j1`. That records the requested job setting and
does not establish single-threaded execution. `/usr/bin/time` records wall,
user CPU, system CPU, and peak RSS. Import startup is measured in its own
process. A fresh operation process checks one byte or range with `decide
+kernel`. The named-reuse phase imports a module containing a batch of newly
checked facts and checks a theorem using those names. The batch phase measures
the same number of newly checked facts in one process. These phases keep
operation cost separate from import startup and do not model one process per
byte.

The run is sequential with concurrency 1. It does not clear the operating
system or Lean caches. The result below is therefore a single host observation,
with process CPU and RSS recorded in the raw JSONL output.

## Loaded-operation estimates

`loaded-estimates.jsonl` pairs identically imported modules containing N
distinct new kernel checks with modules containing N trivial Nat equalities over
the same expected numerals. N is 8, 16, or 32. The pairs cover byte, range,
slice, padded, page-crossing, and EOF groups where at least 32 distinct source
offsets exist. Each row records the exact logical byte count, N, user plus
system CPU for both modules, nominal CPU per kernel check, and the
baseline-subtracted CPU per check. Negative deltas remain negative. No named
theorem reuse is included in these estimates.

`loaded-summary.json` retains all samples and reports the observed variation
for each logical-file/page-size/operation/width/edge group. A bounded synthetic
run with two samples produced 156 loaded estimates across 26 groups. The
complete retained run produced 156 loaded estimates across 52 groups.
`/usr/bin/time` CPU values were cross-checked against
`getrusage(RUSAGE_CHILDREN)` values. Rows where CPU user plus system exceeds
wall time by more than 50 ms are marked `timing_provisional`. The retained
loaded pairs had maximum absolute `/usr/bin/time` versus `getrusage` CPU
disagreement of 20 ms. Wall timing signal error stayed below 64 ms. CPU
accounting matched for all sampled processes. The complete retained process log
has 135 rows whose CPU sum exceeds wall time by more than 50 ms, so those CPU
deltas retain the provisional timing label. The loaded-operation
baseline-subtracted CPU/op values range from -0.018125 s to 0.017500 s in the
two-sample synthetic run. Negative values are retained as measurements of
subtractive noise.

The compact paired per-cell artifact is
[`lean-hdd-tiny-files-paired-results.json`](lean-hdd-tiny-files-paired-results.json).
It has one record for each logical file, page size, operation, width, and edge,
with usable-pair count, N values, sample count, nominal and baseline-subtracted
wall/op and CPU/op ranges. Its layout-comparison records align the 512-byte and
4,096-byte page observations by file, operation, edge, sample, and N. Cells
below measurement resolution remain explicitly labeled and no page-size winner
is derived from pooled extremes.

## First bounded result

The bounded synthetic/real run used one sample and all four files. Its prior
first-check matrix had 128 successful process rows. The complete retained run
has 946 successful process rows, including the prior 586 first checks and the
new matched loaded pairs. The first-check matrix was not rerun for this update.

| Run and phase | Rows | Median wall s | Median user s | Median sys s | Max RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| bounded, import | 8 | 0.385 | 0.260 | 0.135 | 559,608 |
| bounded, first check | 80 | 0.390 | 0.250 | 0.140 | 559,832 |
| bounded, batch-new | 8 | 0.445 | 0.295 | 0.165 | 573,384 |
| bounded, named-reuse | 8 | 0.415 | 0.260 | 0.160 | 559,932 |
| complete, import | 8 | 0.300 | 0.215 | 0.100 | 561,712 |
| complete, first check | 586 | 0.320 | 0.210 | 0.110 | 561,760 |
| complete, batch-new | 8 | 0.605 | 0.655 | 0.995 | 666,584 |
| complete, named-reuse | 8 | 0.435 | 0.305 | 0.120 | 566,240 |

The real inputs measured 502 and 4,087 bytes. Their SHA-256 values were
`f096589f27159d17b26f18ec9df2899db739999ee8a23babe401e6b4816b0f78` and
`c807f5754dacadb6b24d04615168fce8170b77dd16aeb93aa5fd45bfd428555c`.
The complete run used both physical page sizes, both real files, both synthetic
files, all four requested widths, page reads, full-file aligned and unaligned
ranges, and EOF cases. The machine-readable results are in
`/work/out/hdd-tiny-files-A-bounded-real/run.json`,
`/work/out/hdd-tiny-files-A-bounded-real/measurements.jsonl`, and
`/work/out/hdd-tiny-files-A-final/summary.json`. Retained loaded-pair outputs
are under `/work/out/hdd-tiny-files-A-loaded/`, and the complete retained
per-case outputs are under `/work/out/hdd-tiny-files-A-complete/`. The compact
checkpoint receipt is
[`lean-hdd-tiny-files-loaded-receipt.json`](lean-hdd-tiny-files-loaded-receipt.json).

The benchmark does not change the HDD definitions, theorem statements, or
kernel trust policy. It records measurements of the existing readers.
