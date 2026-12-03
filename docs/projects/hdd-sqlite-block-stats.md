# SQLite pinned ELF block statistics

This is a read-only static census of the SQLite shared object produced by
[`tools/hdd-sqlite/build.sh`](../../tools/hdd-sqlite/build.sh). The input is
1,208,128 bytes with SHA-256
`1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660`. The
measurement script is
[`scripts/hdd-bench/sqlite-block-stats/measure.py`](../../scripts/hdd-bench/sqlite-block-stats/measure.py).

## Big functions

Counts below are symbol-table rows. The denominator is the complete set of
2,028 `STT_FUNC` rows in `.dynsym` and `.symtab`, with the rows retained only
when they are defined, positive-size, wholly mapped by one executable
`SHT_PROGBITS` section and one executable file-backed `PT_LOAD`, and the two
file-offset calculations agree. `.dynsym` contributes 339 function rows and
`.symtab` contributes 1,689. The report keeps table and entry-index provenance
for every retained row.

| Size bucket | Rows | Denominator share | Declared machine-code bytes | p50 | p90 | p99 | max |
|---|---:|---:|---:|---:|---:|---:|---:|
| `>= 4096` | 23 | 23 / 2,028 (1.13%) | 274,243 | 10,324 | 21,538 | 42,827 | 42,827 |
| `> 4096` | 23 | 23 / 2,028 (1.13%) | 274,243 | 10,324 | 21,538 | 42,827 | 42,827 |
| `= 4096` | 0 | 0 / 2,028 (0%) | 0 | — | — | — | — |

The 23 `>= 4096` rows are all strictly greater than 4096. The complete
positive mapped set has 1,896 rows and 852,589 declared bytes. The remaining
132 function rows are 126 undefined and six zero-size entries. No mapping,
file-bound, or executable-section exclusions occurred.

The `< 4096` subset has 1,873 rows, 640,608 declared bytes, p50 149 bytes, p90
823 bytes, p99 3,060 bytes, and maximum 4,091 bytes. These values reproduce the
subset reported in [#7434](https://github.com/hiloopai/silmaril-lean/pull/7434),
which excluded the 23 rows at or above 4096. The current census includes those
rows and exposes the exact-threshold buckets.

## Mapped ranges and aliases

The 1,896 retained rows collapse to 1,617 distinct `(file offset, length)`
ranges with 852,589 bytes. There are 279 exact-range alias groups containing
279 extra symbol rows. Counting aliases as rows gives 279 overlap pairs. The
range union has 1,492 intervals and 852,589 bytes. Alias rows are deduplicated
by `(offset, length)` for aggregate code coverage and block counts.

The two executable mapping views are recorded in the generated JSON receipt.
The section-derived offset is required to equal the file-backed executable
`PT_LOAD` offset for each row. The script checks the full range and file bounds
before retaining it.

## Static block heuristic

The complete pass used GNU objdump 2.44, reported as
`GNU objdump (GNU Binutils for Debian) 2.44`, with
`objdump -Dzw -M intel`. Every retained extent starts at a decoded instruction
and is consumed by decoded instruction bytes. The pass recovered 212,667 valid
instruction starts and 52,473 deduplicated basic blocks covering all 852,589
union bytes, so static audit coverage is 100% of the mapped union.

| Block statistic | p50 | p90 | p99 | max |
|---|---:|---:|---:|---:|
| Block bytes | 13 | 30 | 69 | 524 |
| Instructions per block | 3 | 8 | 16 | 152 |

The transfer inventory has 12,090 calls, 25,941 conditional branches, 10,198
unconditional branches, 2,514 returns, and 784 indirect transfers. It validated
35,353 direct in-function targets. A direct target is accepted only when its
address is a decoded instruction start in the same symbol extent. Calls split
after the call and retain fallthrough. Conditional branches split at the
validated target and fallthrough. Unconditional transfers split at validated
targets and terminate fallthrough. Returns and indirect transfers terminate a
block. Calls and direct branches outside the current extent remain unresolved
for this local block heuristic. The 784 indirect transfers and jump-table
targets are unresolved.

No decode gaps or tails occurred in the retained extents. GNU objdump decoded
31,545 NOP bytes as instructions, and the receipt records them as a padding
diagnostic. The analysis does not infer runtime targets, a canonical CFG,
source semantics, or a decompilation.

## Reproduction

Use a fresh output directory for the pinned producer. Docker must use host
networking in this sandbox.

```sh
out=/tmp/sqlite-hdd-$(date +%s)
bash tools/hdd-sqlite/build.sh "$out"
LC_ALL=C readelf --wide --sections --program-headers --dyn-syms --syms \
  "$out/libsqlite3.so" > "$out/readelf-symbols.txt"
python3 scripts/hdd-bench/sqlite-block-stats/measure.py \
  "$out/libsqlite3.so" --readelf "$out/readelf-symbols.txt" \
  --quick --out /work/out/sqlite-block-stats-quick.json
python3 scripts/hdd-bench/sqlite-block-stats/measure.py \
  "$out/libsqlite3.so" --readelf "$out/readelf-symbols.txt" \
  --out /work/out/sqlite-block-stats.json
```

The quick invocation publishes the symbol and mapping audit before the complete
decoder pass. The complete receipt is a measurement summary with tool and
input provenance. No ELF, raw disassembly listing, or annotated assembly is
committed.

The output is written under `/work/out`, where otto copies retained artifacts
to the configured task output store.
