# Lean HDD SQLite source-tree prototype

This prototype gives a Fossil-tracked SQLite 3.54.1 source tree a path-indexed
filesystem view. It is isolated under
[`Silmaril/Machine/HDD/FilesystemPrototype`](../../Silmaril/Machine/HDD/FilesystemPrototype),
with the census and generator under
[`scripts/hdd-bench/sqlite-source-tree`](../../scripts/hdd-bench/sqlite-source-tree).
The existing HDD definitions and theorem headers are the only library dependency.

## Source identity

The input is the extracted `sqlite-src-3540100.zip` archive. The Fossil `F`
records in `manifest` define the tracked file set. The archive SHA-256 is
`387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b`, and the
Fossil check-in is
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
The compact [full manifest](../../scripts/hdd-bench/sqlite-source-tree/fossil-manifest.json)
records every path, Fossil digest, permission, size and computed digest.

The verified census has 2,287 tracked files and 112,957,738 bytes. It contains
2,263 regular files, 24 executable files and no symlinks. The ten test fuzz
databases account for about 65.6 MB and remain part of the tracked census.
The source tree is external input and no archive, generated full tree or Lean
cache is committed.

## Prototype API

[`Defs.lean`](../../Silmaril/Machine/HDD/FilesystemPrototype/Defs.lean) defines
`Path` as a list of string components, `Entry` as a path paired with an existing
`HDD.File`, and `Root` as a source identity plus a list of entries. `lookup?`
performs exact path lookup. `subtree` strips a matching directory prefix and
returns relative paths. `fileSlice?` delegates to `HDD.File.readRange`, retaining
the existing exact length and EOF behavior. The header also provides literal-path
wrappers. [`Thms.lean`](../../Silmaril/Machine/HDD/FilesystemPrototype/Thms.lean)
contains the compact prefix, lookup and subtree facts.

The checked Stage 1 module has seven real files. It includes the 7-byte
`VERSION`, two `.fossil-settings` files, three small `src` files and a 1,929-byte
`src/mem0.c`. The module has one named file definition per selected path and one
deterministic root definition. Its tests cover exact lookup, a directory subtree,
an in-file slice, EOF, and a missing path.

## Reproduction

Run the commands from the repository root after extracting the pinned archive.

```sh
python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py verify \
  /path/to/sqlite-src-3540100 \
  --manifest /tmp/sqlite-source-tree-manifest.json

python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py generate \
  /path/to/sqlite-src-3540100 /tmp/sqlite-source-tree-512 \
  --page-size 512 --name SqliteSourceTree512 \
  --prefix .fossil-settings --prefix src

python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py generate \
  /path/to/sqlite-src-3540100 /tmp/sqlite-source-tree-4096 \
  --page-size 4096 --name SqliteSourceTree4096 \
  --prefix .fossil-settings --prefix src

python3 -I scripts/hdd-bench/sqlite-source-tree/generate.py generate \
  /path/to/sqlite-src-3540100 /tmp/sqlite-source-tree-dry-run \
  --dry-run
```

The `verify` command checks every F-record digest. `generate` reads each selected
file in bounded page-sized chunks and emits deterministic Lean source. `--dry-run`
performs the complete census and selection without writing output. Full-tree
generation is intentionally an opt-in local operation.

## Measured Stage 1 generation

These are measured on the task sandbox with Python 3.11, a warm local filesystem,
and the seven-file selection in
[`stage1.paths`](../../scripts/hdd-bench/sqlite-source-tree/stage1.paths).
The generated source includes the same paths and bytes for both page sizes.

| Page size | Generation time | Lean source bytes | Named files |
|---:|---:|---:|---:|
| 512 B | 0.473 s | 19,750 | 7 |
| 4,096 B | 0.472 s | 18,908 | 7 |

The full-tree verification measured 0.483 s and the full-tree dry run measured
0.497 s. Actual full-tree generation produced 232,804,827 Lean source bytes in
2.485 s at 512 B pages and 227,488,212 source bytes in 2.327 s at 4 KiB pages.
The generated directories were 232,871,572 B and 227,554,959 B respectively,
and remain outside the repository. No compiled `.olean` or Lean build timing is
claimed because a Lean toolchain is unavailable in the execution environment.
The exact commands and compact machine-readable census are tracked beside the prototype.

## Stage 1 Lean build evidence

The exact pinned toolchain compiled the bounded target through PR #7443's prove
workflow after the PR was marked ready. The workflow selected exactly
`+Silmaril.Machine.HDD.FilesystemPrototype.Tests`, which imports the prototype
definitions, theorem header, generated Stage 1 module and six kernel proof tests.
The target completed successfully on the pinned
`leanprover/lean4:nightly-2026-11-05` toolchain. The target build reported
`Tests (157 ms)`, with a prove worker time of 1.05 s and 0.56 s build time. The
full scoped `make check` wrapper then completed successfully in 53.19 s. These
times include hosted cache setup and scoped checks as reported by prove. No
`.olean` byte sizes were exposed by the hosted log.

The generation numbers above measure this prototype's bare generator output only.
They do not claim byte or module-format equivalence with the separate HDD fixture
generator used by task c64475bc / PR #7442. Full 2,287-file Lean compilation and
`.olean` inventory remain later bounded measurements. Full generated source stays
outside the repository.

## References

- [SQLite 3.54.1 Fossil check-in](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
- [SQLite source archive](https://sqlite.org/2026/sqlite-src-3540100.zip)
- [HDD reader API](../../Silmaril/Machine/HDD/Thms.lean)
