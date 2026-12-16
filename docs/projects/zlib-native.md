# Native zlib declarations

[Native.Defs](../../Silmaril/Formats/Compression/Zlib/Native/Defs.lean) provides
the public C types of [zlib](https://zlib.net/) for x86-64 Linux.
The [versioned header](../../Silmaril/Formats/Compression/Zlib/Native/V1_4/Linux64/Defs.lean)
adds the private types, release identity and build flags. Its Deflate, Inflate
and Gz headers can also be imported separately. Neither API imports a
compression implementation. For encoded containers see
[Zlib](../../Silmaril/Formats/Compression/Zlib/Defs.lean) and
[Gzip](../../Silmaril/Formats/Compression/Gzip/Defs.lean).

## Source and configuration

The [1.4 release](https://github.com/madler/zlib/releases/tag/v1.4)
has annotated tag `dd9d5c2d62b52e8acb0e678de5768087eedce914` and
[commit `99623ef7097352da7993ba614161fd6a311e046e`](https://github.com/madler/zlib/tree/99623ef7097352da7993ba614161fd6a311e046e).
The upstream `zlib-1.4.tar.gz` SHA-256 is
`02dd159783677a749c04adbdd02b55b8a2bcc7e054f51b76b549199a916ad584`.
The probe uses the distributed `zconf.h`, GNU C11, `HAVE_UNISTD_H`
and `_LARGEFILE64_SOURCE=1`. This selects signed plain char, LP64,
ordinary enum and record layout, static tables and unprefixed symbols.

The public types are also checked against the upstream
[1.3.1 archive](https://github.com/madler/zlib/releases/tag/v1.3.1)
(SHA-256 `9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23`),
the source release of the project's [GCC and Clang fixtures](../../examples/libs/zlib).
In 1.3.1 with these flags, `deflate_state` was 5952 bytes, `inflate_state`
7160 and `gz_state` 240. Version 1.4 adds `bi_used` and `slid` to deflate,
`reqwrap` and `reqbits` to inflate, and `junk` and `again` to gz state,
which loses `seek`. The private API applies only to the pinned 1.4 build.
No claim is made about the contents of any installed or staged binary.

## Inventory

Names match the upstream typedefs and struct tags. The two anonymous
unions have Lean names. Indices below are zero-based declaration positions.
Indirect means that the field contains pointers by value.

| Source | Object | Members | Bytes / alignment | Direct | Indirect |
|---|---|---:|---:|---|---|
| zlib.h | z_stream | 14 | 112 / 8 | 0, 3, 6, 7, 8, 9, 10 | — |
| zlib.h | gz_header | 13 | 80 / 8 | 4, 7, 9 | — |
| zlib.h | gzFile_s | 3 | 24 / 8 | 1 | — |
| deflate.h | ct_data | 2 | 4 / 2 | — | — |
| deflate.h | ct_data.fc (CtFreqCode) | 2 | 2 / 2 | — | — |
| deflate.h | ct_data.dl (CtDadLen) | 2 | 2 / 2 | — | — |
| trees.c | static_tree_desc | 5 | 32 / 8 | 0, 1 | — |
| deflate.h | tree_desc | 3 | 24 / 8 | 0, 2 | — |
| deflate.h | deflate_state | 61 | 5968 / 8 | 0, 2, 4, 7, 14, 16, 17, 48 | 40, 41, 42 |
| deflate.c | config | 5 | 16 / 8 | 4 | — |
| inftrees.h | code | 3 | 4 / 2 | — | — |
| inflate.h | inflate_state | 37 | 7176 / 8 | 0, 10, 16, 22, 23, 30 | — |
| gzguts.h | gz_state | 22 | 248 / 8 | 3, 6, 7, 20 | 0, 21 |

The three enums occupy four bytes with unsigned-int rank.
`block_state` uses 0–3, `codetype` 0–2 and `inflate_mode` 16180–16211.
The macro-generated ordinal of `inflate_mode.HEAD` is zero.
Inline C arrays use `Vector` with the declared element type and compiled bound.
The private header caches the derived pointer classification of `ct_data`
so that looking up the three tree arrays in `deflate_state` stays within
the default instance-search limit. The `ct_data_free` theorem checks the
result. The pointer lists in the private Thms header are also kernel-checked.
The `stream_metadata`, `deflate_metadata`, `inflate_metadata` and
`gz_metadata` theorems certify agreement with the corresponding default
typed layout down to each field. The private Thms header also exports
`deflate_metadata_in`, `inflate_metadata_in` and `gz_metadata_in` as
proof instances for any aligned C scalar profile. These let instance
search reuse a checked proof for each large record at an abstract ABI.
Each proof uses Lean's `mkDecideProof` to construct a term that the
kernel checks with the ABI still a parameter. This agreement concerns
pointer classification. Carrier widths require separate ABI evidence.
The [single-import checks](../../Silmaril/Formats/Compression/Zlib/Native/V1_4/Linux64/Checks.lean)
use only the versioned theorem header. They check both callback pointer
widths through `target`, infer `FullIn` for `inflate_mode` at an arbitrary
aligned ABI, and prove that classifying the enum as a direct pointer
breaks agreement on Linux x86-64. The enum uses the shared proof for
its stored code and needs no zlib-specific instance.

All 43 typedefs are included, counting aliases for records and enums.
In addition to the public `zlib.h` declarations, `zconf.h` supplies the
byte, integer, size, CRC and void pointer aliases. The private aliases come
from `zutil.h`, `deflate.h`, `deflate.c`, `crc32.c`, `inftrees.h`,
`inflate.h` and `gzguts.h`. The type macros `z_off_t`, `z_off64_t`,
`Z_U4` and `Z_U8` are represented separately. Both offsets resolve to
signed long here. Plain char and both long ranks retain their C identities.

## Using the types

```lean
module
import Silmaril.Formats.Compression.Zlib.Native.Thms

open Silmaril Silmaril.Formats.Compression.Zlib.Native

example (s : z_stream) :
    (z_stream.reflectedFields z_stream.field.zalloc).get s = s.zalloc :=
  stream_alloc s

example : PointerTo.Target in_func = (voidp → TypedPtr (TypedPtr Byte) → uInt) := rfl
```

`TypedPtr` holds a 64-bit address. Its target records the pointee,
including const qualification or a callback signature. A void result uses
`Unit`. The signatures of `alloc_func`, `free_func`, `in_func`,
`out_func` and `compress_func` distinguish argument order, pointer depth
and result. Nullability describes the carrier's ability to represent zero.
No callback invocation, referent validity, ownership or null policy of a
particular operation follows.

The public `internal_state` is an incomplete target without layout or
pointer-freedom evidence. The deflater completes the tag privately.
The inflater casts its own distinct state through the same public pointer.
In `gz_state`, both the exposed prefix `x` and the embedded stream
`strm` contain pointers. The C union alternatives describe overlapping
storage without a stored tag. `gz_header` is an in-memory API object.
Packing it would still leave addresses and native integer widths in place.

## Reproduce

Use the repository's pinned Lean, Bash, curl, Python 3.12 or later
with matching libclang Python bindings, GCC and Clang on x86-64 Linux.
On Debian the bindings are in `python3-clang`. Run the
[suite](../../tests/zlib/check.sh) from the repository root.

```sh
tests/zlib/check.sh
```

The suite downloads both release archives over HTTPS, builds Checks and
Axioms with warnings treated as errors, runs the two compiler comparisons
and replays Checks in a fresh kernel. It exits nonzero on failure.

| Environment variable | Behavior |
|---|---|
| `ZLIB_ARCHIVE_DIR` | If nonempty, read `zlib-1.4.tar.gz` and `zlib-1.3.1.tar.gz` from this directory without downloading or modifying either archive. A missing file fails the suite. |
| `PYTHON` | Python executable with `clang.cindex` installed. Defaults to `python3`. |
| `TMPDIR` | Temporary storage for downloaded archives, extracted sources and probes. Defaults to the system temporary directory. |
| `PATH` | Supplies `lake`, system `gcc`, system `clang`, and `curl` for downloads. |

Relative paths are resolved from the repository root. For a run without
network access, provision the pinned Lake dependencies and both archives
first. The suite cleans up its temporary files.

```sh
PYTHON=/usr/bin/python3 ZLIB_ARCHIVE_DIR=/path/to/archives tests/zlib/check.sh
```

The [probe](../../tests/zlib/native.py) checks the exact SHA-256 for each
release filename before extracting the verified bytes. The same pins apply
to local and downloaded inputs. It inventories file-scope types in all 15 root C translation
units for 1.4 and in the public headers for 1.3.1. Libclang supplies the
ordered declarations and recursively classifies by-value storage. GCC and
Clang compile static assertions against the original sources for sizes,
alignments, offsets, compatible types and enum codes. The generated Lean
consumer compares the same inventory with typed fields, geometry, names,
codes and pointer metadata. It also checks `CTypeLike`, `CTypeLikeIn`,
`PointerMeta.Full` and `PointerMeta.FullIn` for every struct, union and
enum in the inventory. It requests `FullIn` with an arbitrary aligned
C scalar profile and `PointerFree` for each pointer-free type using
instance search. These compiler comparisons are regression
checks. Kernel-checked claims live in the two Thms headers. Axioms audits
the imported native declarations, including generated instances.

For `z_stream` and `gz_header` the probe also checks sizes, alignments
and all offsets under `Z_SOLO` on i386 (GCC and Clang) and Win64 (Clang).
These checks exercise explicit geometry only. The chosen address carrier
does not fit i386 and the chosen long carriers do not fit either target.
No private layout, byte codec or full cross-platform binding is asserted.

## Coverage boundaries

The probe excludes system headers, function prototypes and bodies, global
objects, non-type macros, examples and contrib. It does not model inactive
branches. These include `z_once_t` (atomic or fallback `z_once_s` under
`DYNAMIC_CRC_TABLE` or `BUILDFIXED`) and the 16-bit Turbo C
`ptr_table_s` / `ptr_table`. `ZLIB_DEBUG` adds deflate counters and
`LIT_MEM` replaces `sym_buf` with `d_buf` and `l_buf`. Together
they yield a 5992-byte state. `ZLIB_CONST` changes the target of
`next_in` while preserving the stream size. Both compilers check these
differences. Short enums, packed structs, alternate table bounds, prefixed
builds and platform-specific type substitutions require separate models.
