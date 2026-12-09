# HDD pilot slice benchmark

`bench.py` runs kernel-checked slice equalities against one raw input. It takes
paths to generated artifacts and their Lean adapters so a run can use the same
driver across producers and tree implementations.

## Run a scoped matrix

Run from the repository root with the pinned Lean toolchain, Linux GNU `time`,
and Python 3.11 or later. Build the adapter modules first, or supply their ingest
commands and enable `--ingest`. Put externally built `.olean` roots on `LEAN_PATH`.

```sh
lake env python3 -I scripts/hdd-bench/bench.py \
  --config /path/to/matrix.json --input /path/to/artifact.elf \
  --output /tmp/hdd-entry-crossing \
  --profile selective --case elf-entry --case cross-all --timeout 15
```

Omit the case and profile filters to run the complete configured matrix. Use
`--sector` for a single-geometry smoke check, `--samples` for fresh-process
repetitions, and `--heartbeats`, `--memory-mib`, `--rec-depth`, and `--timeout`
to set the per-process budgets. Ingest is opt-in and each command has its own
`--ingest-timeout`. Lean checks run sequentially with one thread.

The driver computes one candidate value per range with `int.from_bytes(..., "little")`
and records the input SHA-256. Every sector configuration uses the same offset,
length, and expected `Nat` for that range.

| Case | Offset | Length | Purpose |
| --- | ---: | ---: | --- |
| `aligned-512` | 512 | 512 | One 512-byte sector wholly within a 4 KiB sector |
| `unaligned-512` | 513 | 512 | Same width, shifted by one byte |
| `elf-magic`, `elf-machine`, `elf-entry` | 0, 18, 24 | 4, 2, 8 | Fixed ELF64 fields |
| `elf-program-offset`, `elf-section-offset` | 32, 40 | 8, 8 | ELF64 table offsets |
| `cross-all` | 4093 | 8 | Crosses the 4096 boundary in every sector geometry |
| `no-op` | 4096 | 0 | Empty read, expected zero |
| `zero`, `padding` | configured | configured | In-file zero data and producer-designated zero padding |

## Adapter contract

The JSON configuration has a `variants` array containing one entry per sector
size, 512, 1024, and 4096. Use the same positive `leaf_bytes` target, a multiple
of 4096, and the same `fanout` of at least two for all three. Each variant reports
its actual topology in `topology`, for example the height, node count, leaf count,
and stored-sector count. Use consistent units across variants. The top-level
`zero` and `padding` objects supply `offset` and `length` for their cases. Both
windows must be nonempty, within the logical file, and all zero. An optional
top-level `input_sha256` pins the artifact.

For each profile provide a `default` binding, case-specific bindings, or both.
Bindings name the Lean imports and an exposed `Nat → Nat → Option Nat`
declaration. The reader takes absolute byte offsets and byte lengths and returns
the packed little-endian value. A case-specific adapter may expose only the
required leaves. For an import-only comparison, use the same reader in both
profiles and add the extra imports in the full profile. Profile names are user
chosen and must match across selected sectors.

Example variant and binding, with paths relative to the repository root or absolute.

```json
{
  "sector_bytes": 512,
  "leaf_bytes": 16384,
  "fanout": 8,
  "topology": {"height": 2, "nodes": 27, "leaves": 23, "stored_sectors": 619},
  "ingest": [
    {"name": "compile adapter", "argv": ["lake", "build", "--wfail", "+Pilot.S512.Header"]}
  ],
  "profiles": {
    "selective": {
      "elf-entry": {
        "imports": ["Pilot.S512.Header"],
        "reader": "Pilot.S512.Header.read",
        "sources": ["Pilot/S512/Header.lean"],
        "oleans": [".lake/build/lib/lean/Pilot/S512/Header.olean"]
      }
    }
  }
}
```

List the same scope of sources and `.olean` files for each geometry. The driver
sums the paths supplied by the adapter and also reports `.olean.private` and
`.olean.server` bytes when present. A transitive size comparison requires a
complete inventory from the adapter. Configured ingest steps run as argument
arrays from the repository root. Supply only commands you intend to run and
label the generation and compilation steps individually when both are measured.

## Read the measurements

`run.json` records the inputs, configuration, toolchain, and proof budgets.
`measurements.jsonl` records status, wall time, peak RSS in KiB, Lean profiler
counters, artifact sizes, and paths to the generated sources and raw logs. A
failed or timed-out phase is recorded and the run exits unsuccessfully after
the other cases. Sector and leaf-target counts describe the blocks intersected
by a range under the declared geometry. Actual tree topology comes from the
adapter metadata.

| Phase | Work in a fresh process |
| --- | --- |
| `ingest` | One configured command |
| `import` | Import the adapter modules |
| `first-proof` | Import the same modules and prove the equality with `decide +kernel` |
| `proof-import` | Import the resulting proof module |
| `reuse` | Import that proof and use the named theorem at its original type |
| `audit` | Check the reused theorem’s transitive axiom set against repository policy |

Lean’s `import` and `type checking` profiler counters are recorded independently.
`type checking` includes all declarations in the phase, including the auxiliary
lemma created by `decide +kernel`. The whole-process measurements also include
Lean startup, elaboration, and `.olean` serialization. The import runs are cold
with respect to the Lean process. Filesystem caches remain as the host maintains
them, so ingest and run order can affect observations. GNU `time` reports peak
RSS for the largest reported process during ingest. GNU `time` records wall time
at centisecond resolution. A timeout uses supervisor wall time and reports
`null` when the RSS reading is unavailable.

`--wide-nat` separately measures 24-bit right shifts and 512-bit low masks of
dense, synthetic operands with the three sector bit widths. An operand module
stores the wide constants before the theorem timing. These phases still include
Lean type checking and equality with the expected result, whose numeral size
varies. They characterize these operations in isolation from tree traversal.

Tree shape, occupancy, literal widths and zero compression can all vary with
geometry and input. Report them with the sampled ranges and import inventory.
Each equality checks just its requested slice. Performance comparisons apply to
the configured artifact, geometry, import closure and toolchain.

## ELF header checks

Import `Silmaril.Formats.ELF.HeaderSlice.Defs` for the decoder and `Thms` for
the proof API. `decode` checks the ELF64 little-endian identification, version,
header size, ordinary table numbering and present-table spans at the supplied
file size. `check` accepts a candidate `Silmaril.Formats.ELF.Header` through
the same decoder. `check_eq_true_iff` ties a successful check to the reference
little-endian byte interpretation once the adapter supplies `Agree` on the
fixed header fields. `headerIs_unique` gives uniqueness of that header record
for those bytes and file size. The adapter supplies the file size and the
connection to its backing bytes. The scope is the fixed fields and numerical
table span bounds. `readelf -h` can propose a candidate for the kernel to check.
