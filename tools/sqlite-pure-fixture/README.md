# SQLite pure IR target fixture

Start with `sqlite3_setlk_timeout` in the default corpus and matched Clang
3.54.1 builds. With `SQLITE_ENABLE_SETLK_TIMEOUT` and
`SQLITE_ENABLE_API_ARMOR` absent, both straight-line bodies return
`SQLITE_RANGE` for signed `ms < -1` and `SQLITE_OK` otherwise.
`sqlite3MemRoundup`, `sqlite3_libversion_number`
and `sqlite3_threadsafe` are replay controls with existing exact-state
proofs for those two artifacts.
[Existing proofs](../sqlite-leaf-check/README.md)

[`fixture.json`](fixture.json) pins the shared objects, symbol counts,
ranked identifiers, proposed contracts, and diagnostic configurations.
[`replay.py`](replay.py) builds the shared objects and emits the bytes
and decode evidence. The builds use official amalgamations. All addresses
are ELF virtual addresses at zero load bias. Symbol extents are half-open
and start at the ABI entry.

## Replay

From the repository root with Python 3.11 or newer and GNU binutils:

```sh
scratch=$(mktemp -d)
python3 -B tools/sqlite-pure-fixture/replay.py --corpus-only \
  "$scratch/build" "$scratch/corpus"
```

For all profiles, use Linux x86-64 with GNU binutils 2.44 (Debian
`2.44-3`), GCC 14.2.0 (`14.2.0-19`), Clang and LLVM 19.1.7
(`1:19.1.7-3+b1`), glibc and glibc headers `2.41-12+deb13u4`,
Linux headers `6.12.115-2`, Git, and curl. The matrix uses the original
pinned builder and compares the resulting full ELF digests. The default
and small unstripped ELFs come from the corpus. The other two release ZIP
digests are in [the release manifest](../../corpus/sqlite/releases.toml).

```sh
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/full"
```

The build path must be new. Use `--reuse-builds` to replay with an
existing build directory. With `--llvm`, replay also compares the
instruction offsets and bytes of every A/B symbol with LLVM objdump. The
profile JSON files retain the census. `targets.json` joins the curated
contracts with matching symbol rows, sizes, offsets, body hex and
normalized instructions. Empty body lists represent absent matching
symbols. Source coordinates pair the embedded source filename with a
physical line number in the 3.54.1 amalgamation. The matrix passes the
same compiler and linker flags to both drivers. The default corpus uses
a separate recipe.
[Matrix builder](https://github.com/hiloopai/silmaril-lean/tree/a29561a4a16ee37a98e569412a4b8ede52e47793/reports/sqlite/elf-comparison) · [Default corpus receipt](../../corpus/elf/sqlite/x86_64/receipt.json) · [Small receipt](../../corpus/variants/sqlite/3.54.1/small/x86_64/O2/unstripped/receipt.json)

## Measurement scope

The denominator is defined executable `.symtab` `STT_FUNC` rows in
the shared object. Row counts retain aliases and zero-size symbols,
with a separate count for distinct nonempty extents. The scan joins
symbol and section extents to executable file-backed segments, checks
dynamic relocation write spans, then walks the reachable GNU objdump
instruction boundaries from the symbol entry. The whitelist is for
scalar GPR instructions. Both edges of a conditional branch are visited.
C includes rejected bodies and cases outside the whitelist. The inventory
covers symbols, so inline regions are outside its denominator.
The default GCC corpus has 1,626 symbol rows and 1,617 distinct nonempty
extents. Of those rows, 31 are A, one is B, and 1,594 are C.

- **A** has a straight-line register-only path to a plain SysV `RET`,
  which reads the eight-byte return slot.
- **B** has in-region acyclic branches or a pinned diagnostic cycle
  with a separately audited bound. The loop on `sqlite3VarintLen`
  shifts a u64 by 7 each iteration. The loop on
  `vdbeSorterTreeDepth` raises the i64 limit from 16 by factors of 16,
  reaching 2^32 within seven iterations for any signed i32 input.
- **C** includes stack or object memory, RIP-relative data and addresses,
  external control transfers, and regions that lack enough supported
  evidence. Its blocker strings describe where the syntactic walk stops.
  The ranked fixture also lists inline-only stock targets that can be built
  with the diagnostic recipe.

A/B classify machine syntax. A translation proof still needs exact ABI
and state effects, a contract for defined input values, and flag semantics.
Across compilers, compare return values and required ABI effects. The
flag and scratch-register observations may be machine-body specific.
The timeout's forms are in `X86.Ext`. The errno specialization uses
`Ext9` register BT. The GCC conversion additionally needs immediate
IMUL and ADC from `Ext9` and the 16-bit SAR form from `Narrow9`.
[Call-graph inventory](../sqlite-call-graph/README.md) · [Source atlas](https://github.com/hiloopai/silmaril-lean/pull/5404)

## Lean proof coverage

The Python replay produces measurements. The independent Lean checker
replays conditional machine-execution certificates for all 245 stock A
rows, including `sqlite3_global_recover`. Its signed timeout result theorem
covers the four matched GCC and Clang objects for 3.50.4 and 3.54.1. Its
acyclic result theorem covers the two byte-identical Clang
`sqliteErrorFromPosixError` spans in the 3.54.1 stock matrix and diagnostic
builds. These certificates take executable entry mapping and a valid
SysV return slot as premises. The original three controls also have the
ELF placement and relocation checks in #5506.
[Checker and certificate replay](../../docs/projects/databases/sqlite-pure-translation.md) · [ELF proofs](../sqlite-leaf-check/README.md)
