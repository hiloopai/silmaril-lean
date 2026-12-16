# tar archives

The POSIX ustar interchange format: 512-byte header records, data padded to
whole records, and a two-record end-of-archive marker, with a proved round trip
between writing and reading archives.

## Definitions

[`Formats/Tar/Defs.lean`](../../../Silmaril/Formats/Tar/Defs.lean):

| Concept | Definitions |
| --- | --- |
| Numeric fields | `encodeOctal` (zero-filled octal, NUL-terminated), `decodeOctal` (also leading spaces, `<space>` terminators and GNU base-256), `decodeOctalOrZero` (blank device fields) |
| Pathnames | `splitPath` into `prefix` (≤ 155 bytes) and `name` (≤ 100), at the last `/` that fits; `joinPath` |
| Entries | `Entry` (name, mode, owner, mtime, `TypeFlag`, link name, user and group names, device numbers, data); `Entry.admissible`: what ustar stores without loss |
| Headers | `headerRecord`, `headerChecksum` (byte sum with `chksum` as spaces), `encodeHeader`, `parseHeader` (checks magic and checksum; accepts GNU's `ustar  \0`) |
| Archives | `encode`, `decode` (stops at the first zero record), `blockArchive` (pad to `tar -b` blocks); `encodeArchive`, `decodeArchive` on `ByteArray` |
| `.tar.gz` | `compressGz`, `decompressGz`, through `Compression.Gzip.compress` and `decompress` |

## Results

[`Formats/Tar/Thms.lean`](../../../Silmaril/Formats/Tar/Thms.lean), proofs in
`Silmaril/Proofs/Formats/Tar/`:

- `parseHeader_encodeHeader`: a written header reads back as the same entry and
  data size; `encodeHeader_checksum`: its `chksum` field is the POSIX checksum.
- `roundTrip`, `decode_encode_append`: admissible entries are written, and read
  back exactly, whatever follows the end-of-archive marker
  (`decode_blockArchive`).
- `encode_isSome_iff`: `encode` fails exactly when some entry is not admissible;
  it never truncates a name or wraps a number.
- `decodeArchive_encodeArchive`, `decompressGz_compressGz`: the same through
  `ByteArray` and gzip.
- Known answers: the 10240-byte archive GNU tar 1.35 writes for one small file
  (`--format=ustar`, numeric owner) is `blockArchive 20` of `encode`'s output,
  and `decode` reads it back.

Scope: text fields must be UTF-8. pax extended headers and GNU long-name records
are returned as ordinary entries; their records are not applied. Base-256 is
read, never written, so data is limited to `8 ^ 11 - 1` bytes.

## References

- IEEE Std 1003.1-2017 (POSIX.1-2017), `pax`, "ustar Interchange Format":
  <https://pubs.opengroup.org/onlinepubs/9699919799/utilities/pax.html>
- GNU tar manual, "Basic Tar Format":
  <https://www.gnu.org/software/tar/manual/html_node/Standard.html>

## Check

```sh
lake build --wfail Silmaril.Formats.Tar.Thms
```

## Opt-in C and wire views

[Wire.Records](../../../Silmaril/Formats/Tar/Wire/Records.lean) mirrors the
file-facing declarations in GNU tar 1.35, `src/tar.h`. Importing it does
not import the archive or compression codecs. The separate
[Wire.Defs](../../../Silmaril/Formats/Tar/Wire/Defs.lean) reader uses the
existing tar checksum, numeric reader, magic constants and flag definitions.
Neither import changes the entry codec above.

| Lean type | C member size in bytes | Interpretation |
| --- | ---: | --- |
| `V7` | 257 | Common fields through `linkname`, ending before ustar magic |
| `Ustar` | 500 | POSIX header, also used for pax `x` and `g` |
| `OldGNU` | 495 | Common first 345 bytes, times, volume offset, four descriptors, extension flag and real size |
| `Sparse` | 24 | Two 12-byte numeric fields for offset and byte count |
| `SparseHeader`, `StarExt` | 505 | 21 descriptors and a continuation flag at byte 504 |
| `Star` | 500 | 131-byte prefix followed by access and change times |
| `StarIn` | 512 | Four descriptors starting at 356, real size, times and trailer |
| `Block` | 512 | GNU's seven overlapping alternatives, including `RawBlock` |

The C declaration has no stored union tag. `StarExt` shares
`SparseHeader`'s type and occupies its own union alternative. V7 uses the
first nine fields of the POSIX member. Arrays of C characters are modeled as
unsigned octets to preserve all bit patterns. The sparse arrays contain
inline records. Every member has alignment one on x86-64 SysV (default),
i386 SysV and Win64. Packing introduces no gaps or changes in these profiles.
The C member sizes exclude the remaining bytes of the file block. The whole
512-byte `RawBlock` retains them, including nonzero bytes. No host address,
Lean constructor tag or machine-endian integer appears in the file model.

### Reflection

A client importing only `Silmaril.Formats.Tar.Wire.Records` can infer
`HasPointerInfo Block`, `PointerFree Block`, `PointerMeta.Full Block CScalar`
and `PointerMeta.FullIn abi Block CScalar` at default limits. The
[import regression](../../../Silmaril/Formats/Tar/Wire/RecordsImport.lean)
checks these queries and the default and explicit evidence for every struct.

`CReflect.shapeOf` exposes a single alternative for each struct and seven
for `Block`. For example, `OldGNU.field.sp` selects a typed
`Vector Sparse 4`, and `Block.reflectedArms.get? 3` returns the old GNU
member only when that constructor is active. No constructor is inferred
from a raw byte array. `CTypeLike` binds declaration indices to the
default storage tree, and `CTypeLikeIn` uses the chosen ABI.

`block_coherent` and `block_coherentIn` certify that the pointer metadata
agrees with the selected storage tree and typed field providers. Both the
declared and tree policies use the payloads. There is no tag. The generated
union uses one field per arm and requests no independent arm provider. A
regression supplies a separate, geometrically valid provider for the raw
buffer. Keeping that arm grouped or marking its independent metadata as
unknown both fail `FullIn`. With unknown metadata, a nonempty vector of
blocks cannot be certified free, while an empty one can. Supplying the
shared fixed-byte evidence for just the independent arm restores `FullIn`.
`block_tree_free` transfers positive pointer freedom to the storage tree for
any aligned C scalar table. This does not certify a 512-byte width on custom
tables. The `star_coherentIn` instance checks the 18 star fields individually to avoid
costly instance search on an abstract ABI.
`block_pointerFree`, `v7_pointerFree` and `block_payloads` prove positive
freedom and rule out unknown union payloads. The raw arrays use the shared
`PointerMeta.Bytes` classification. `Block.storedFields` retains the
generated evidence for all seven alternatives using a larger local instance
search limit. Nested clients can use the default limit. These claims describe
the file-facing C declarations. They do not apply to the runtime storage of
`Entry` or a parsed, list-based `PaxRecord`. The tests distinguish an empty
vector of parsed records, which stores no elements, from a nonempty vector
whose element metadata is unknown.

### Reader contracts

- `block?` accepts exactly 512 bytes. `member?` projects a checked span by
  layout and declaration index. It does not select an active union member.
- `header?` also checks the unsigned checksum over all 512 bytes, treating
  positions 148–155 as spaces. The stored checksum must be octal. It
  recognizes POSIX magic/version, GNU magic, a POSIX header with a
  `tar\0` trailer, and a V7 header with a zero tail. POSIX flags `x` and
  `g` identify pax metadata. A zero end block fails the header check.
  These signatures are hints. Ordinary pax members look like ustar, and
  unmarked star headers may also look like ustar.
- The result certifies the signature and checksum only. `Header.mode?`
  separately reads the full number without masking special bits. Numeric
  projections accept octal or a leading `0x80` followed by big-endian bytes.
  Negative base-256 values, historic signed checksums and semantic validation
  of names, permissions and sizes are outside this reader.
- Offset 345 is a pathname prefix in ustar and an access time in old GNU.
  The wire reader never combines GNU time bytes with the name. The older
  `parseHeader` above uses ustar prefix semantics even with GNU magic.
- `SparseSlot.read?` projects one descriptor using an inline `Fin 4` or
  continuation `Fin 21` index. `Sparse.extent?` decodes the two numbers.
  All-NUL unused slots fail numeric decoding. The caller selects a layout
  and follows continuation flags. There is no extent ordering, overlap,
  file-size or continuation-chain validation.
- [Wire.Pax](../../../Silmaril/Formats/Tar/Wire/Pax.lean) also works alone.
  Pass the declared payload to `pax?` without block padding. Each decimal
  length counts the digits, space, nonempty keyword, equals sign, value
  and final LF in bytes. Keys exclude NUL and LF. Values may contain an
  equals sign or LF. `PaxRecord.bytes` retains the original length spelling,
  order and duplicate keys. The reader does not apply overrides, interpret
  GNU sparse maps or long-name payloads, reconstruct files or extract paths.

[Wire.Thms](../../../Silmaril/Formats/Tar/Wire/Thms.lean) proves exact raw
block recovery, preservation of the input and checksum on successful header
reads, union geometry, the overlap at 345, sparse slot bounds and mode
projection after encoding a C member. For every accepted pax payload,
`pax_exact` proves that concatenating the records’ bytes reproduces the
entire input.

### Verification

Run the [tar suite](../../../tests/formats/tar/check.sh) from the repository
root. It needs the pinned Lean toolchain and Lake dependencies, Bash, GNU
tar with xz, GNU coreutils, sed, GCC and Lean's bundled Clang. It runs the
warning-fatal build, transitive axiom audit, archive and compiler probes, and
fresh kernel replay. It takes no arguments.

```sh
tests/formats/tar/check.sh
```

By default the script uses curl over HTTPS. It verifies the SHA-256 pins for
all three inputs before reading any archive, then checks the extracted
`src/tar.h` against a separate pin. A missing file or digest mismatch
fails the suite. All probes use temporary copies.

| Environment variable | Behavior |
| --- | --- |
| `TAR_FIXTURES_DIR` | If nonempty, read `tar-1.35.tar.xz`, `sparse-formats.tar` and `star.tar` from this directory. Relative paths resolve from the caller's directory. The same pins apply with no download fallback. |
| `TMPDIR` | Parent of the temporary directory, which is removed on exit. Defaults to the system temporary directory. |
| `LEAN_NUM_THREADS` | Passed through to Lean and Lake. |
| `TAR_OPTIONS` | Cleared so user options cannot change the generated fixtures. |

For offline use, preinstall the toolchain and Lake dependencies and supply
the pinned files.

```sh
TAR_FIXTURES_DIR=/path/to/fixtures tests/formats/tar/check.sh
```

The compiler probe checks aggregate sizes, alignments, member offsets and
widths against the file-facing parts of [GNU tar 1.35](https://ftp.gnu.org/gnu/tar/tar-1.35.tar.xz).
It uses 172 static assertions per compiler and target, including the V7
boundary at `magic`. The archive probe reads newly generated V7, ustar, GNU
and pax files and the [Go 1.23 sparse fixture](https://github.com/golang/go/blob/go1.23.0/src/archive/tar/testdata/sparse-formats.tar).
The latter covers 95 extents in the old GNU representation and the bytes of
pax sparse versions 0.0, 0.1 and 1.0. The [Go star fixture](https://github.com/golang/go/blob/go1.23.0/src/archive/tar/testdata/star.tar)
exercises the trailer and time fields. Star sparse coverage is geometric. See the [GNU sparse format descriptions](https://www.gnu.org/software/tar/manual/html_node/Sparse-Formats.html).
