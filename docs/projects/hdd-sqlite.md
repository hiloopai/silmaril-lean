# SQLite producer for the Lean HDD pilot

The pilot input is an unstripped SQLite 3.54.1 shared object built for the
Linux x86-64 System V ABI. Its SONAME is `libsqlite3.so.0`. Use the file and
hash in [the candidate record](../../tools/hdd-sqlite/pilot.elf.json) to identify
the byte input to the Lean fixture generator.

## Rebuild and compare

Run from the repository root on a Linux x86-64 Docker host. The metadata and
reproducibility checks use Python 3.10 or newer on the host. Docker pulls the
producer image by its `linux/amd64` manifest digest.

```sh
out=build/sqlite-hdd/pilot
bash tools/hdd-sqlite/build.sh "$out"
python3 -I -W error tools/hdd-sqlite/elf_metadata.py \
  "$out/libsqlite3.so" "$out/elf-header.readelf.txt" > "$out/elf-candidate.json"
diff -u tools/hdd-sqlite/pilot.elf.json "$out/elf-candidate.json"
```

Choose a fresh directory for `out`. The producer leaves `libsqlite3.so`,
the toolchain versions and two `readelf` transcripts there. The default
example location is under the git-ignored `build/` directory. The command
below starts two independent containers with fresh build directories,
compares the two files byte for byte, checks both headers against `readelf`,
and compares both candidate records with the committed record. CI runs the
same check.

```sh
bash tools/hdd-sqlite/check.sh
```

## Source and environment

The producer uses the tracked
[`sqlite3.c`](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
from the SQLite 3.54.1 amalgamation. This single translation unit includes the
header contents. `build.sh` checks its SHA-256 before compiling.

| Pin | Value |
| --- | --- |
| `sqlite3.c` size | 9,582,521 bytes |
| `sqlite3.c` SHA-256 | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `SQLITE_SOURCE_ID` | `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |
| Upstream archive | [sqlite-amalgamation-3540100.zip](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip) |
| Archive SHA-256 | `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` |
| Archive SHA3-256 | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |

The archive provenance comes from the corpus pins. The build reads the
vendored file directly and needs only the compiler image from the network.
[Package pin](../../corpus/sqlite/package.toml) · [Release pins](../../corpus/sqlite/releases.toml)

| Build environment | Value |
| --- | --- |
| Image | `docker.io/library/gcc:14.2.0-bookworm@sha256:82549aa8f90ada3236a8be70c74543132a76662ef33f0c3271ed802b81584a82` |
| Platform | `linux/amd64` |
| Compiler and target triple | GCC 14.2.0, `x86_64-linux-gnu` |
| Assembler, linker and `readelf` | Debian GNU Binutils 2.40 (`2.40-2`) |
| libc and development files | Debian glibc `2.36-9+deb12u10` |
| Linux headers | Debian `linux-libc-dev` `6.1.137-1` |

The pilot uses `-O2 -g0 -march=x86-64 -mtune=generic -fPIC` and the corpus
default `-DSQLITE_THREADSAFE=1`. It compiles `sqlite3.c` to `sqlite3.o` with
`-ffile-prefix-map="$work"=. -frandom-seed=sqlite3 -Werror -Werror=date-time`.
Each build starts in its own temporary working directory. The producer fixes
`LC_ALL=C`, `TZ=UTC`, and `SOURCE_DATE_EPOCH=1792161920` (the UTC instant in the
source ID). `-Werror=date-time` also guards against wall-clock date and time
macros. The link uses `-fuse-ld=bfd -shared -Wl,--build-id=none,-soname,libsqlite3.so.0`
and `-lm`. The file is copied as linked, with no build ID or debug info and
with `.symtab` retained. The reproducibility claim covers the file bytes in
this environment. Output file modification times follow the filesystem.
[Exact producer commands](../../tools/hdd-sqlite/build.sh)

## Artifact and candidate values

| Measurement | Value |
| --- | --- |
| File size | 1,208,128 bytes |
| SHA-256 | `1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660` |
| BLAKE3 | `bc000205e9e7e1cb4ad4ac6ed6b92eb8a905c00ce3b32039209268e8a215f6bd` |

The candidate record also contains SHA-512. The BLAKE3 value was measured with
the `blake3` Python package version 1.0.8 and can be reproduced with `b3sum`.

The ELF header has magic `7f 45 4c 46`, class 2 (`ELF64`), data encoding 1
(little-endian), OS ABI 0 (System V), machine 62 (`EM_X86_64`), and type 3
(`ET_DYN`). The ELF header version is 1, the entry address and flags are 0,
and the section-name string table index is 28. File bounds below use
half-open byte ranges.

| Structure | File offset | Entry size | Count | File bounds |
| --- | ---: | ---: | ---: | --- |
| ELF header | 0 | 64 | 1 | `[0, 64)` |
| Program header table | 64 | 56 | 8 | `[64, 512)` |
| Section header table | 1,206,272 | 64 | 29 | `[1206272, 1208128)` |

The oracle decodes fixed-width ELF64 little-endian header fields, compares
them with `readelf --wide --file-header`, and checks the calculated table
ends against the file size. It expects ordinary ELF numbering and nonempty
tables. The table bounds cover the header arrays. Segment and section
contents remain outside this check. These observations supply candidate
inputs for the later Lean proof, which must establish its own claims from
the fixture bytes. [Candidate record](../../tools/hdd-sqlite/pilot.elf.json)

## Follow-on presets

For an optimization comparison, add a named GCC `-O0` preset with the same
source and environment, changing only `-O2`. For a compiler comparison, add
a named Clang `-O2` preset with its own digest-pinned `linux/amd64` image and
explicit target and linker. Preserve the SQLite configuration, path and time
controls, and strip and build-ID choices. Record the resolved driver link
arguments and repeat the same two-build and header checks for each accepted
preset. Each preset gets its own output directory, hashes, and candidate
record. The existing native compiler replay documents a GCC/Clang comparison
and why their implicit linker arguments can change dependencies.
[Native compiler replay](../../corpus/sqlite/equivalence/native-compilers/README.md)
