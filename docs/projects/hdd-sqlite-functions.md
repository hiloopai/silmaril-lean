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
