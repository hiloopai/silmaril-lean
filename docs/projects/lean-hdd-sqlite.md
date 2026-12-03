# SQLite HDD fixture

This fixture binds one producer file to the sparse HDD core at 512-byte, 1 KiB and
4 KiB sector widths. All three generated stores are checked in from the same
1,208,128-byte `libsqlite3.so` produced by `tools/hdd-sqlite/build.sh`. The
producer candidate fixes SHA-256
`1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660` and the
ELF header values. The stores use a 32 KiB leaf target and fanout four. Their
`Store.toml` files record the source identity, producer path, candidate, hash and
zero-tail range. The generator verifier compares every generated file byte for byte.

## Reproduce

Use a new output directory and the pinned producer command.

```sh
out=build/sqlite-hdd/pilot
bash tools/hdd-sqlite/build.sh "$out"
python3 -m venv /tmp/lean-hdd-env
/tmp/lean-hdd-env/bin/pip install -r tools/lean-hdd/requirements.txt
/tmp/lean-hdd-env/bin/python examples/lean-hdd-sqlite/fixture.py generate \
  "$out/libsqlite3.so" --stores build/sqlite-hdd/generated
/tmp/lean-hdd-env/bin/python examples/lean-hdd-sqlite/fixture.py verify \
  "$out/libsqlite3.so" --stores build/sqlite-hdd/generated
```

The scoped workflow rebuilds the producer, verifies all three stores and compiles
the generated roots and proof slices under `HddSqlite.S512`, `HddSqlite.S1024` and
`HddSqlite.S4096`.

## Proof slices

Each geometry has a `Header` module that decodes the fixed ELF64 little-endian
header from the generated file. `headerIs_candidate` uses
`HeaderSlice.check_eq_true_iff` and exact byte agreement. `header_unique` transports
the decoder uniqueness theorem to any header satisfying the same abstract byte
source and file-size scope.

Each geometry also has `FileFacts`. These facts route first and second 32 KiB
leaves through named generated branch modules, certify a complete first sector,
check an eight-byte window crossing a leaf boundary, and check zero padding at
logical EOF. The proof scope excludes executable behavior.

## Benchmark

`bench_config.py` configures `scripts/hdd-bench/bench.py` for the same absolute
ranges at all three sector sizes.

```sh
python3 -B examples/lean-hdd-sqlite/bench_config.py > /tmp/hdd-matrix.json
lake env python3 -I scripts/hdd-bench/bench.py \
  --config /tmp/hdd-matrix.json --input build/sqlite-hdd/pilot/libsqlite3.so \
  --output /tmp/hdd-bench --samples 1 --wide-nat \
  --case aligned-512 --case unaligned-512 --case elf-entry \
  --case cross-all --case no-op --case zero --case padding
```

The benchmark records cold imports, first kernel reductions, proof-module imports,
named theorem reuse, allowed axiom audits, source and OLean inventories, wall time,
peak RSS, source ranges, leaf targets, topology and common expected `Nat` values.
The measured run is retained under `/work/out/hdd-sqlite`.

The fixed-header scope checks identification, file and machine fields, entry and
table offsets, flags, sizes, counts, section-name index and half-open table bounds
against the exact file size. Program and section contents and executable semantics
remain outside this pilot's proof scope.
