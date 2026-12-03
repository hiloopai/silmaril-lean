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

The script records exact commands and source hashes in `run.json`, and one JSON
object per measured process in `measurements.jsonl`. It invokes the generator
from [tools/lean-hdd/lean_hdd.py](../../tools/lean-hdd/lean_hdd.py) and verifies
the archive before selecting real files. The output directory is required to be
new.

The first bounded pair can be run without the archive download by using a local
archive path and selecting the generated output rows for `synthetic-512` and
`synthetic-4096`. The default run includes the pair and the two verified real
files.

## Process phases and measurements

Every process is single-threaded with `lean -j1`. `/usr/bin/time` records wall,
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

## First bounded result

The bounded synthetic/real run used one sample and all four files. It had 128
successful process rows. The complete matrix used one sample and the same four
files. It had 634 successful rows.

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
`/work/out/hdd-tiny-files-A-final/summary.json`.

The benchmark does not change the HDD definitions, theorem statements, or
kernel trust policy. It records measurements of the existing readers.
