# Gzip member and ZIP archive layouts

[The gzip wire header](../../../Silmaril/Formats/Compression/Gzip/Wire/Defs.lean)
and [the ZIP records](../../../Silmaril/Formats/Zip/Records.lean) describe fixed
parts of the formats. Each `@[c_struct packed]` has unsigned little-endian fields,
alignment one, typed `field` indices and `getter` projections. For example,
`CentralHeader.field.localOffset` is ordinal 16 and its four bytes begin at
offset 42. This field and the ZIP64 offsets are file coordinates. No field in
these wire records denotes a process address.

`R.read?` reads a fixed prefix through the generated getters, including any
signature as an ordinary field. It accepts trailing bytes. The framing functions
check signatures and delimit variable fields. `Blob.bytes x` emits the packed
image. An explicit `R.layout abi` still describes the **packed** declaration.
Native C alignment can insert gaps and tail padding. The default profile is
x86-64 System V. The examples also check selected i386 System V and Win64
geometries. These geometry checks do not select a different byte order.

| Format | Fixed record | Bytes | What follows |
| --- | --- | ---: | --- |
| gzip | FixedHeader | 10 | Optional fields selected by FLG, then compressed data |
| gzip | ExtraHeader | 4 | LEN bytes |
| gzip | Trailer | 8 | End of member |
| ZIP | LocalHeader | 30 | Name, extras, compressed data, optional descriptor |
| ZIP | CentralHeader | 46 | Name, extras, comment |
| ZIP | EndRecord | 22 | Archive comment |
| ZIP64 | End64 | 56 | Extensible data sector, then locator |
| ZIP64 | Locator64 | 20 | Ordinary end record |
| ZIP | ExtraHeader / SectorHeader64 | 4 / 6 | Payload of the declared length |
| ZIP | ArchiveExtraHeader / DigitalSignature | 8 / 6 | Opaque bytes |
| ZIP64 | Sizes64 | 16 | Local size pair, uncompressed first |
| ZIP | UnicodeHeader / NtfsTimes | 5 / 24 | Unicode bytes / end of time attribute |
| ZIP | Descriptor32 / SignedDescriptor32 | 12 / 16 | End of entry |
| ZIP64 | Descriptor64 / SignedDescriptor64 | 20 / 24 | End of entry |

## Gzip

`Silmaril.Formats.Compression.Gzip.Wire.member? bytes compressedSize`
takes exactly one member and the compressed byte count supplied by the caller.
It returns the raw fixed header, the existing `GzipHeader.Header`, optional
XLEN and FHCRC words, payload span and trailer. The header must consume exactly
the space before the payload. The [existing parser](../../../Silmaril/Formats/Compression/GzipHeader/Defs.lean)
checks magic, method 8, reserved flags, XLEN, name and comment terminators and
the low 16 bits of the header CRC-32. FTEXT is preserved. Extra data stays
available even when the optional `subfields?` interpretation fails.

ISIZE means uncompressed length modulo 2³². This reader cannot use it to locate
the end of a DEFLATE stream. It neither inflates data nor checks trailer CRC
or ISIZE against output. For stream boundaries, content checks and concatenated
members, see the [existing gzip decoder](deflate-zlib-gzip.md).

## ZIP

[Silmaril.Formats.Zip.archive?](../../../Silmaril/Formats/Zip/Defs.lean)
recognizes a contiguous, single-disk, unencrypted archive. It searches the final
65,557 bytes backwards for the last end-record candidate whose comment reaches
EOF and whose entire framing succeeds. `archiveAt?` checks a caller-selected
candidate. All span arithmetic uses natural numbers after decoding the wire
integers. The result retains directory order and separately lists local entries
in increasing file-offset order. Payloads are spans in the original input.

* The directory ends at the ordinary end record or at a ZIP64 V1 end record.
  In the latter case the locator immediately precedes the ordinary end record.
  Counts, disk numbers and coordinates must agree wherever the narrow record
  has no sentinel. ZIP64 record size excludes the first 12 bytes and includes
  at least 44 bytes. Extensible blocks use a 16-bit ID and a **32-bit** length.
* Directory parsing consumes the declared span exactly, including optional
  archive-extra and digital-signature records. Entry count is bounded by the
  available bytes divided by 46 before iteration. When the directory ends
  immediately before the ordinary end record, both count fields may literally
  equal 65,535. When a ZIP64 tail intervenes, 0xffff can instead stand for
  the wide count.
* Local records must tile the area before the directory starting at byte zero.
  Names, flags, method, sizes and CRC must agree with the directory. With bit 3,
  local CRC and sizes may also be zero. The descriptor must match the directory.
  Encryption bits 0 and 6 and masking bit 13 are rejected. Bit 11 is available
  as `Flags.utf8`. Names and comments remain byte strings.
* `Descriptor` is an untagged C union over four packed records. Its maximum
  storage is 24 bytes. `Descriptor.bytes` emits only the active arm. A ZIP64
  **size** sentinel in either header requires 64-bit sizes. Without a size
  sentinel, the exact span between payload end and the next record selects
  the width. This admits libarchive's 24-byte ZIP64 descriptors on small
  entries. The span also determines signature presence, even if an unsigned
  descriptor's CRC is itself 0x08074b50. Descriptor sizes are compressed first.

[Extra fields](../../../Silmaril/Formats/Zip/Extra.lean) retain their original
IDs, order and data, including unknown IDs. Ordinary extras use 16-bit lengths.
The reader requires exactly one ZIP64 extra when replacements are needed and
none otherwise. Central replacements occur only for sentinel fields, in the
order uncompressed size, compressed size, local offset, disk number. Local
ZIP64 replacements require both sizes. Truncated and surplus bytes fail.

Optional views decode extended timestamps (central and local forms), Unicode
path/comment headers, variable-width Unix UID/GID bytes, and NTFS attributes
including the three FILETIME words. They preserve raw integer bits and do not
validate Unicode, its checksum or calendar values. Failure of one of these
views does not discard the underlying extra. Unknown compression methods and
other flags are retained. This profile does not implement split archives,
self-extracting prefixes, alignment gaps, compressed or encrypted directories,
ZIP64 V2, extraction, decompression, content CRC checks or signature verification.
Successful framing alone does not establish conformance or safe extraction.

## Evidence and reproduction

The [gzip](../../../Silmaril/Formats/Compression/Gzip/Wire/Thms.lean) and
[ZIP](../../../Silmaril/Formats/Zip/Thms.lean) theorems prove fixed-reader round
trips for arbitrary field values, selected sizes and positions, the active
descriptor's byte length and payload containment. ZIP entry types also tie
payload length to the resolved compressed size. Full archive parsing, variable
fields and directory consistency are exercised by regression tests. There is
no theorem of full archive round trip or equivalence to an external decoder.

### Suite runner

In a checkout containing the shared reflection macros and pointer metadata,
the combined integration runner needs one command for both gzip and ZIP.

```sh
ARCHIVE_REFLECTION=1 bash scripts/archive-wire/check.sh
```

For the standalone archive suite, run `bash scripts/archive-wire/check.sh`.
Both modes build the two example roots with warnings fatal, check the
fixtures, audit transitive axioms, replay both closures together in a fresh
kernel, and read the full 65,535- and 65,536-entry archives. A failed step
returns a nonzero exit status. Allow several minutes with warm dependencies.

The [runner](../../../scripts/archive-wire/check.sh) needs Bash, standard
Unix tools, Python 3 with zlib, and Lake on `PATH`. It checks the Lean
nightly against [lean-toolchain](../../../lean-toolchain). Lake may fetch the
dependencies pinned by [lake-manifest.json](../../../lake-manifest.json).
The suite downloads no archive inputs and needs no network once the toolchain
and Lake dependencies are present. It compares regenerated small files with
the checked-in byte arrays and verifies the SHA-256 digests of the embedded
libarchive file and both generated count fixtures before using them.

| Environment variable | Default | Effect |
| --- | --- | --- |
| `ARCHIVE_REFLECTION` | `0` | Set to `1` to require the shared struct, union, shape and pointer metadata providers. Missing providers fail the run. |
| `ARCHIVE_BSDTAR` | `0` | Set to `1` to also recreate the libarchive fixture with `bsdtar` on `PATH`. Both modes reopen the pinned file with Python. |
| `TMPDIR` | System temporary directory | Use an absolute, writable directory for temporary sources, compiled checks and archive files. |
| `LEAN_NUM_THREADS` | Lean default | Inherited by Lake and Lean. |

The two archive flags accept only `0` or `1`. The
[reflection test](../../../scripts/archive-wire/reflection.py) writes a temporary
Lean module from an independent table of 19 record types and four descriptor arms.
It checks all 91 field ordinals, names, types and projections, singleton and
union variants, default and explicit bindings, pointer freedom, empty pointer
and unknown lists, and selected offsets. Its declarations undergo the same
axiom audit and kernel replay as the archive modules. It also checks that an
unsigned offset does not infer a pointer and that the archive wrapper without
metadata does not infer pointer freedom.

### Individual checks

To run individual steps from the repository root, use

```sh
lake build --wfail +Silmaril.Formats.Compression.Gzip.Wire.Examples +Silmaril.Formats.Zip.Examples
python3 -I scripts/archive-wire/fixtures.py
lake env lean -DwarningAsError=true -DautoImplicit=false scripts/archive-wire/Axioms.lean
lake env leanchecker --fresh Silmaril.Formats.Compression.Gzip.Wire.Examples
lake env leanchecker --fresh Silmaril.Formats.Zip.Examples
```

The [fixture check](../../../scripts/archive-wire/fixtures.py) reproduces and
reopens five byte arrays in the Lean examples using CPython 3.13.5 on Linux
and zlib 1.3.1. A nonseekable output forces descriptors. Temporarily lowering
Python's ZIP64 size threshold exercises a full ZIP64 tail on three data bytes.
The all-flags gzip fixture extends a library-written header and is independently
checked by zlib. Pass `--bsdtar` to reproduce the sixth fixture with libarchive
3.7.4. All six are embedded in the Lean tests, which reject every strict prefix,
exercise corrupt lengths, signatures, offsets and checksums, and show that
payload corruption can pass a framing check.

For the [large count regression](../../../scripts/archive-wire/count.py), run
`python3 -I scripts/archive-wire/count.py`. It writes two temporary archives
with distinct empty entries, reopens them with Python, and runs the full Lean
reader. Both ordinary end records contain 0xffff in each count field. Only
the 65,536-entry archive has a ZIP64 tail. The small Lean regression also
rejects a two-entry directory that claims 65,535 entries.

| Fixture | Bytes | SHA-256 |
| --- | ---: | --- |
| classic | 205 | `835ae953e1b43c971d6aa76c6b2b30dc6198c23393c46a2a5b31863e2a5a2d4c` |
| stream32 | 143 | `eab0d32901e50eb77e69b06e60eb54bb95fea99ff767efab6cf7f051128b63ca` |
| stream64 | 267 | `6eaab52f65fae46f8605f114aff75fb8c757597f07d9bc9986283cd3c626eeff` |
| libarchive64 | 274 | `795e38102f8e9f1ddba4d485d68165cf72ec48b2690dbd86fae5a0f088fbc697` |
| named | 25 | `a6e931a3abeaf08fd579425e78cd800f5b2a3f55d55483972eae3f5810331330` |
| allFlags | 38 | `f0178e4231f230cd3fc77524db7727a1440f8a0e859d5f901f3806a7e3df02b9` |
| 65,535 entries | 5,613,812 | `4a36eae24f0701d14562fd40b26ae46f167f3298ff5d644afd7cd2397c9872fc` |
| 65,536 entries | 5,613,974 | `c115b4adee9f544a8da6f7c86ff693e0a133d95dd5bfa8bde6eaf548f26c6506` |

## References

* [RFC 1952, §§2.2–2.3.1.2](https://www.rfc-editor.org/rfc/rfc1952#section-2.3)
* [PKWARE APPNOTE.TXT](https://pkware.cachefly.net/webdocs/casestudies/APPNOTE.TXT),
  §§4.3.7–4.3.16, 4.4, 4.5.3–4.5.5 and 4.6.8–4.6.9.
  Consulted 6.3.11 preliminary, SHA-256
  `1a61ac9c3efe22a15866d8be4f15cdc62aa39369b08ff0ec1b242394cc72e1ae`.
* [Info-ZIP extra field descriptions](https://libzip.org/specifications/extrafld.txt)
