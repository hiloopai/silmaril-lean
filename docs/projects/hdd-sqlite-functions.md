# SQLite executable-function eligibility receipt

This audit fixes the byte windows used by the SQLite HDD function-read
measurement. It is derived from the pinned producer
[`tools/hdd-sqlite/build.sh`](../../tools/hdd-sqlite/build.sh), whose rebuilt
`libsqlite3.so` is 1,208,128 bytes with SHA-256
`1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660`. The
candidate record is [`tools/hdd-sqlite/pilot.elf.json`](../../tools/hdd-sqlite/pilot.elf.json).

## Eligibility rule

The script scans both `.dynsym` and `.symtab`, retaining defined `STT_FUNC`
entries with positive `st_size` strictly below 4096. A retained virtual range
must lie wholly inside one executable `SHT_PROGBITS` section and one executable
file-backed `PT_LOAD`. The section-derived and segment-derived file offsets must
agree, and the range must end within the ELF bytes. The complete deterministic symbol rows, including names, table/index provenance, exact offsets, and widths, are published in [`eligible-ranges.json`](../../scripts/hdd-bench/sqlite-functions/eligible-ranges.json). The private receipt supplied with `--out` additionally records the expected bytes for the later Lean checks.

GNU `readelf` is recorded as a transcript/version input for audit comparison.
It does not supply the proof bytes or replace the ELF checks. The receipt's
`bytes_hex` fields are the external byte inputs consumed by the later Lean
checks.

## Pinned counts

| Quantity | Count or bytes |
| --- | ---: |
| `.dynsym` function entries | 339 |
| `.symtab` function entries | 1,689 |
| Eligible symbols, including table duplicates | 1,873 |
| Symbol-declared byte sum | 640,608 |
| Distinct `(offset,width)` ranges | 1,595 |
| Distinct-range byte sum | 592,145 |
| Union intervals | 1,474 |
| Union coverage | 592,145 |
| Exact-range aliases | 278 groups, 278 extra rows |
| Overlap pairs | 278 |
| 4 KiB sector crossings | 154 |
| 32 KiB leaf crossings | 20 |

The symbol-table exclusions are 126 undefined entries, six zero-size entries,
and 23 entries with `st_size ≥ 4096`. No IFUNC, unbacked, mapping-disagreement,
or file-bounds exclusions occurred in this ELF. The file is unstripped because
`.symtab` and `.strtab` are present. `.dynsym` and `.symtab` rows remain
separately identified, so duplicate exports and aliases are counted in the
symbol numerator while distinct and union coverage are reported independently.

## Reproduce

```sh
out=/tmp/sqlite-hdd-$(date +%s)
bash tools/hdd-sqlite/build.sh "$out"
LC_ALL=C readelf --wide --sections --program-headers --dyn-syms --syms \
  "$out/libsqlite3.so" > "$out/readelf-symbols.txt"
python3 scripts/hdd-bench/sqlite-functions/eligibility.py \
  "$out/libsqlite3.so" --readelf "$out/readelf-symbols.txt" \
  --out /work/out/sqlite-function-eligibility.json
```

The resulting receipt is the handoff manifest for the kernel-checked function
proof batch. It contains the exact offsets and widths, rather than generated
ELF stores or caches.

## Kernel pilot

The first bounded proof batch used the generated `HddSqlite.S{512,1024,4096}.Full.read` readers from the active fixture checkout. It proved five distinct eligible ranges at each of the three sector geometries, for 15 successful `decide +kernel` theorems and 7,761 independently proved payload bytes. The selected widths were 10, 65, 95, 2,405, and 12 bytes. The 2,405-byte range crosses a 4 KiB sector boundary, and the selected set includes 4 KiB and 32 KiB boundary-crossing cases.

Three fresh-process repetitions used the pinned nightly toolchain with `-j1`, `-M2048`, `-DwarningAsError=true`, and `-DautoImplicit=false`. Aggregate child CPU was 35.24 seconds, mean elapsed time was 3.5096 seconds, maximum observed RSS was 1,118,240 KiB, and gross payload throughput was 0.0002202 MB per aggregate CPU second. This is a pilot shard covering 5 of 1,873 eligible symbol rows, not a full-function result. The raw measurement is retained at `/work/out/hdd-sqlite-function-pilot-measurement.json`.

## C7 4 KiB route result

The detached C7 run used the generated 4 KiB tree, checked route certificates,
`readRange_inFile`, and local leaf reductions. It did not use a full-tree
`decide`. All 1,595 distinct ranges were proved, covering the full 592,145 distinct bytes. This includes all 145 distinct 4 KiB sector-crossing ranges and all 19 32 KiB leaf-crossing ranges. The eligibility scope has 278 alias groups and 1,474 union intervals covering 592,145 bytes.

The 1,576-range contained proof process took 82.3579 seconds elapsed, 1,457.66 aggregate child CPU seconds, and 4,154,544 KiB maximum RSS. The 19-range leaf-crossing append batch then passed in 4.2777 seconds through Lake, with an independently invoked Lean process taking 0.5985 seconds and 0.65 child CPU seconds. Matched import-only
runs took 3.1990 to 4.1880 seconds and 11.04 to 12.64 child CPU seconds, with
1,114,860 to 1,116,856 KiB RSS. These are fresh-process measurements from the
pinned nightly toolchain. The machine-readable summary is
[`c7-final-summary.json`](../../scripts/hdd-bench/sqlite-functions/c7-final-summary.json). The earlier [`route-summary.json`](../../scripts/hdd-bench/sqlite-functions/route-summary.json) remains the pre-append intermediate result.

The `hdd_route` tactic was separately compiled and passed on a named
`@[hdd_fact]` wrapper around one generated route theorem. Generated route
entries currently have no `hdd_fact` attribute, so the full batch records and
uses explicit named route certificates.


The passed theorem-module set is recorded exactly in `c7-final-summary.json`. It includes the reader/full-file modules, the three 4 KiB tile modules, all 4 KiB leaf modules, and the two scratch proof modules `HddFunctionRoute4096.RouteBatchLocal` and `HddFunctionCrossLeaf4096.CrossLcaBatch`. The cross-leaf proof unfolds only the local lowest common tree node, applies `Tree.readRange_branch_cross` to form the two-leaf append, and closes each resulting local read with kernel reduction.

The timing audit observed one direct Lean process under `-j1`. The sandbox exposes cgroup v1 with a raw CPU quota of 2,400,000/100,000, which is 24 CPUs, a 24-CPU cpuset, and a 726,299,660,288-byte memory limit. GNU `/usr/bin/time` is unavailable. CPU figures therefore use independent child `rusage` and are reported as observed aggregate CPU, with no worker-slot estimate.


## Direct-Lean timing and replay

The final timing uses the pinned `lean` executable directly. Every run reused the same captured `/work/out/hdd-c7-lean-env.txt` from `lake env env`, with `-j1`, `-M4096`, `-DwarningAsError=true`, and `-DautoImplicit=false`. Three proof/import pairs passed for the contained 1,576-range batch and three matching pairs passed for the 19-range cross-leaf batch.

| batch | proof wall mean | proof CPU mean | matched import CPU mean | matched delta CPU mean | gross MB/CPU s | delta MB/CPU s | proved bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| contained | 65.186 s | 1,202.11 s | 0.320 s | 1,201.79 s | 0.0004781 | 0.0004782 | 574,749 |
| cross-leaf | 0.6727 s | 0.6233 s | 0.2933 s | 0.3300 s | 0.0279080 | 0.0527152 | 17,396 |
| full distinct union | — | 1,202.733 s | 0.6133 s | 1,202.12 s | 0.0004924 | 0.0004925 | 592,145 |

Gross rates divide actual proved distinct bytes by observed aggregate child CPU. Delta rates subtract the matched import-only CPU before division. No theorem reuse is included as new payload. Whole-session setup is excluded because these are direct Lean invocations with the captured environment. Lake-wrapper observations remain separate.

The process evidence and all per-sample user/sys/RSS rows are in [`direct-lean-timing.json`](../../scripts/hdd-bench/sqlite-functions/direct-lean-timing.json). The replay generator is [`generate_proof_sources.py`](../../scripts/hdd-bench/sqlite-functions/generate_proof_sources.py). A reproducible replay from a detached fixture checkout is:

```sh
python3 scripts/hdd-bench/sqlite-functions/generate_proof_sources.py \
  --fixture /tmp/hdd-sqlite-proof \
  --elf /tmp/hdd-sqlite-proof-producer/libsqlite3.so \
  --out /tmp/c7-regenerated
LEAN_PATH="$(sed -n 's/^LEAN_PATH=//p' /work/out/hdd-c7-lean-env.txt)
export LEAN_PATH
/tmp/elan-home/toolchains/leanprover--lean4-nightly---nightly-2026-11-05/bin/lean \
  -j1 -M4096 -DwarningAsError=true -DautoImplicit=false \
  --root=/tmp/hdd-sqlite-proof /tmp/c7-regenerated/RouteBatchLocal.lean
/tmp/elan-home/toolchains/leanprover--lean4-nightly---nightly-2026-11-05/bin/lean \
  -j1 -M4096 -DwarningAsError=true -DautoImplicit=false \
  --root=/tmp/hdd-sqlite-proof /tmp/c7-regenerated/CrossLcaBatch.lean
```

The generator reports 1,576 contained and 19 cross-leaf ranges. It emits proof source only. The fixture stores and producer ELF remain external inputs.


An isolated counter check recorded `/proc/PID/stat`, summed `/proc/PID/task/*/stat`, cgroup-v1 `cpuacct.usage`, and child `rusage`. A one-process 2-second Python calibration measured 1.98 CPU seconds, 2.05 CPU seconds by cgroup accounting, and 189 ticks at 100 Hz. The contained pair measured 63.408 seconds wall, 1,146.52 child CPU seconds, 1,154.66 cgroup CPU seconds, 114,650 PID ticks, and 114,538 summed task ticks. The counters agree in scale, but task counts and high system CPU indicate substantial kernel or helper activity. CPU throughput remains observational and is excluded from claims of validated Lean compute throughput. Compact evidence is [`/work/out/hdd-c7-independent-cpu-fixed.json`](/work/out/hdd-c7-independent-cpu-fixed.json).
