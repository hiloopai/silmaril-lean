# DASL JSON and NDJSON results

The matched 1.17 MB Clang AST build improved by 32% after layout-check
reuse. The wide 1.13 MB JSON build improved by 3%. A checked build at
tens-of-MiB scale remains unmet. The importer proves `Source.Document` for
the captured bytes and publishes checked DASL path equations. Producer
correctness is a separate claim. [Source and path contract](../../../docs/projects/formats/dasl-json.md)

## Revisions and captures

The profiled before and after builds used
`5ccfa0dee8d66d5312fa0413f560f9d031fb4960` and
`a4c343cf8b4b15750f13b86656a7b84d8386509a`.
The corresponding published revisions have the same importer, replay, and
dependency pins. [Profiler-only revision](https://github.com/hiloopai/silmaril-lean/commit/79e889e228f47ef973aa717b482982c2337a2848) · [Layout reuse revision](https://github.com/hiloopai/silmaril-lean/commit/1e9294c522f5430e75d0abb9cdf42e1b2b6778f0) · [Squash on main](https://github.com/hiloopai/silmaril-lean/commit/a58737fc0a613d18fc1fd1f9cf7335ef6651cb19)

| Capture | Bytes | SHA-256 of the input bytes |
| --- | ---: | --- |
| Wide JSON, 4,200 fields plus late array | 1,125,642 | `d6ef62011cc72a244dca1fb0cc603d55854a32902002b00925018adc61545d6b` |
| NDJSON, 4,200 rows | 1,183,290 | `37e2dce7054f141e3701d74413ce87adfda4644ccf4736704b77d69f8dca3c16` |
| Clang fixture | 100,271 | `fed1c3b88892569efffb4ac6056a66f0012cd0c85800f6ba1896dd6044f42be0` |
| Raw Clang, 12 copies | 1,173,315 | `c5485f61f5c54d18d91b862bec21773c5eeffb1c7bf9d89bf88ba24fe8c7f1b5` |
| Raw Clang, 64 copies | 6,257,282 | `1a76a1bd1c863e26504f3587c6dca2c26cc3a8dd722ee4adc8e2b088fa91b570` |
| Raw Clang, 512 copies | 50,168,959 | `dd306bcec138a006cdcc683df8d05705672a43e59beda65e2b3fde95fcc58e24` |

The native producer was pinned to Debian Clang 19.1.7 on
`x86_64-pc-linux-gnu`. Pointer IDs can vary between dumps. Preserve a
generated capture and verify its SHA-256 before comparing timings.
[Producer pins and recipe](../../../tools/dasl-producers/README.md)

## Profiled MiB pairs

Each pair used identical bytes and path requests in both builds. Timings
are single measurements on Linux x86-64 with prebuilt dependencies and OS
caches left in place. Lean was `nightly-2026-11-05` at
`67dafde474fbaf278d6d7f822068549bf6e532fa`, with lock SHA-256
`b2a70b04d5715a1487521eac08b31a359f65db826c059a2e1f577aafcfd45d51`.
The guarded runs used one Lean worker, `-M8192`, stock heartbeat and recursion
options, and the importer's existing aggregate command budget.

| Phase or size | Wide JSON, before → after | Raw Clang, 12 copies, before → after |
| --- | ---: | ---: |
| Build wall | 664.73 → 644.05 s | 753.81 → 515.09 s |
| Read bytes | 1.59 → 1.41 ms | 1.31 → 1.85 ms |
| Scan and plan | 419 → 423 ms | 603 → 608 ms |
| Declaration emission | 12.6 → 11.9 s | 49.4 → 46.4 s |
| Kernel declaration checking | 646 → 626 s | 673 → 435 s |
| `.olean` serialization | 5.20 → 5.16 s | 30.2 → 31.9 s |
| Build peak RSS (KiB) | 2,520,900 → 2,541,404 | 4,891,972 → 4,922,488 |
| Public `.olean` (bytes) | 876,712 → 876,712 | 4,409,952 → 4,409,952 |
| Private `.olean` (bytes) | 51,064,832 → 51,336,832 | 195,753,024 → 197,560,368 |
| Import only, public dataset | 0.67 → 0.68 s | 0.68 → 0.63 s |
| One late path, public dataset | 0.65 → 0.66 s | 0.71 → 0.62 s |
| Few paths, public dataset | 0.62 → 0.71 s | 0.72 → 0.62 s |

Lean's profiler counters are exclusive. The builds emit noncomputable
data and have no native compilation phase. Kernel checking dominated both
builds. In the Clang pair, the kernel counter accounts for 238 s of the
239 s wall-time reduction. Scan and planning took under 0.61 s even in the
slower run. Every source window receives a kernel check. The reuse applies
to the width, byte packing, and grammar of identical layout fragments.

Each consumer row is a separate successful Lean process using only the
public dataset artifact. Peak consumer RSS across these runs was
1,904,676–1,907,032 KiB, including library imports. Full traversal of the
optimized Clang root hit the stock kernel recursion limit at 5.98 s.
Its runtime `#eval` failed to compile the noncomputable root. The profiled
wide pair and profiler-only Clang build did not repeat full traversal.

## Earlier synthetic MiB runs and stock controls

The initial probes used the [command head](https://github.com/hiloopai/silmaril-lean/commit/6e38bcbdc7df94e20be8d0e5e0ab50b72ddfd32b)
that landed in [#7003](https://github.com/hiloopai/silmaril-lean/pull/7003).
They used the pinned toolchain with default limits and no stage profiler.
Their modules also checked path examples during the build.

| Capture | Checked build wall | Peak RSS (KiB) | Public bytes | Private bytes | Stock runtime parse / traversal |
| --- | ---: | ---: | ---: | ---: | ---: |
| Wide JSON | 558.20 s | 2,527,848 | 876,344 | 51,065,192 | 7.63 / 1.19 ms |
| NDJSON | 636.11 s | 3,236,888 | 2,556,152 | 83,881,328 | 17.61 / 5.19 ms |

Three follow-up consumer processes each loaded both public datasets.
Import-only, one late path, and two late paths passed in 0.66, 0.67, and
0.75 s. Full kernel traversal hit stock recursion depth for both roots
(wide 1.50 s, NDJSON 0.78 s). Both runtime traversals reported noncomputable
roots. The layout optimization was not measured on this MiB NDJSON capture.

Stock `Lean.Json` runtime parsed the same bytes, observed the late paths,
and traversed the trees. These are runtime results without a kernel source
certificate. The separate stock `rfl` path attempts on the same two captures
ended with type mismatches. The [older stock benchmark](../../../tools/dasl-json-stock-baseline/README.md)
at `320420634470801a691a1a6ebd938e22324c15b3` used different inputs and proof
workloads. Its 64 KiB JSONL run completed through concordance. Its 1 MiB run
passed first-page selective import and Lake confirmed 31 of 256 pages at
the 420-second remaining-pages guard. Wide rows hit proof recursion limits.
Those measurements do not supply a matched speed ratio.

## Raw Clang guard ladder

These checkpoints precede layout reuse. The small fixture replay recorded
revision `f5d91d85102ebd478be9c096cca5719b7c57477a` and completed its full
kernel count in 6.37 s. The direct guarded logs for the other rows do not
record the exact checkout revision. The larger guards expired inside the
import command, before a dataset artifact or traversal was available.

| Capture | Wall guard | Checked build wall and outcome | Peak RSS (KiB) | Standalone scan wall |
| --- | ---: | --- | ---: | ---: |
| Clang fixture | 240 s | 56.43 s, passed | 2,196,400 | 0.70 s |
| 12 copies | 900 s | 704.75 s, passed | 4,896,544 | 1.92 s |
| 64 copies | 180 s | 180.08 s, timed out | 2,392,144 | 4.62 s |
| 512 copies (47.8 MiB) | 120 s | 120.08 s, timed out | 2,442,568 | 27.91 s |

The 12-copy capture also hit a 600-second guard before the 900-second run
succeeded. The separate scanner and stock runtime completed on the larger
captures. With a separately generated 512-copy capture, SHA-256
`df43c6abc7bd8039add101a912fd3bfb20cfd870dc52b14e8a0d272a328a712d`,
the replay at `f5d91d85102ebd478be9c096cca5719b7c57477a` also reached its
10-second ingest guard (10.04 s and 2,007,964 KiB peak RSS). The guarded
logs locate the stop in the import command and provide no stage breakdown.

## Guarded commands

Use the [replay](README.md) to regenerate the synthetic input or generate
a fresh raw AST. Run the profiled pairs from both published revisions
above, against the same preserved bytes for the raw AST. The primary late
paths are `["late",2,"target"]` for wide JSON, `[4199,2,"target"]`
for NDJSON, and `["inner",76,"inner",2,"inner",3,"kind"]` for Clang
12. Use the small fixture or a saved raw capture in a scratch directory.

```sh
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-wide \
  --case wide --count 4200 --seconds 900 --memory-mib 8192 --profile
python3 -I scripts/dasl-json/replay/replay.py /tmp/dasl-many \
  --case many --count 4200 --seconds 900 --memory-mib 8192
# Replay the historical ladder with --case clang-small, clang-12,
# clang-64, or clang-512 and the corresponding guard in the table.
# With a preserved capture and a Dataset.lean using dasl_json:
lake build --wfail +Silmaril.Formats.Dasl.Json.Elab.Checks
/usr/bin/time -v timeout --kill-after=5 900 lake env lean \
  --root="$case_dir" -j1 -M8192 -DautoImplicit=false -DwarningAsError=true \
  -Dprofiler=true -Dprofiler.threshold=1000000 \
  -o "$case_dir/Dataset.olean" "$case_dir/Dataset.lean"
```

The original direct ladder probes used `timeout --kill-after=10` and
phase markers around `dasl_json`. The replay supplies fresh public-only
consumers via `lean --setup` with a 60-second guard. Full kernel traversal
uses `import all Dataset` and an `rfl` node count. Runtime traversal probes
`#eval` separately. Generated sources, artifacts, and logs stay in scratch
directories.

For the profiled artifacts in the table, use the replay's module imports
and root name `Data`, with the following certificate names in order.
The replay generates its own certificate names and phase marker commands.

| Capture | `paths` clause |
| --- | --- |
| Wide JSON | `[p0 = ["late",2,"target"], p1 = ["late",1], p2 = ["k00000"], missing = ["k99999"]]` |
| Raw Clang, 12 copies | `[p0 = ["inner",76,"inner",2,"inner",3,"kind"], p1 = ["inner",76,"kind"], missing = ["inner",77]]` |
