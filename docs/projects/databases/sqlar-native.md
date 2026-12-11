# Native immutable SQLAR listing

`sqlar-lean --native -l FILE` and `sqlar-lean ar --native -tf FILE`
use a Lean database reader and the existing [SQLAR planner](sqlar.md).
The flag is restricted to listing, including verbose output, selectors and
shell dry run. Other operations with this flag are usage errors (exit 2).
A snapshot, profile, record, codec or selection error exits 1 with a
diagnostic on stderr. A successful listing exits 0 with the ordinary listing
on stdout. There is no subprocess, SQL connection, write, extraction or
fallback to the default reader. Host output failures can leave partial stdout.

## What is checked

The [image adapter](../../../Silmaril/Formats/Sqlite/Sqlar/Native/Image.lean)
opens page 1 and the SQLAR table root with the existing
[rowid cursor](../../../Silmaril/Formats/Sqlite/BTree/Rowid/Defs.lean).
It consumes each cursor through EOF, including overflow, and uses
[`Record.Parsed.values?`](../../../Silmaril/Formats/Sqlite/Record/Defs.lean)
on every record. It uses `Integrity.SchemaRow.ofRecord?` for textual DDL
and handles the NULL DDL of automatic indexes separately. There is no
SQLAR-specific page or varint decoder.

The [native projection](../../../Silmaril/Formats/Sqlite/Sqlar/Native/Defs.lean)
interprets exactly five storage values. The name is TEXT, mode is a
nonnegative INTEGER, mtime and sz are signed INTEGERs, and data is NULL,
TEXT or BLOB. It applies the [SQLAR member and tree checks](sqlar.md#archive-observation),
including type bits, name safety, duplicate and ancestor conflicts.
Equal-length BLOBs are raw. Shorter BLOBs must decode to exactly sz bytes
using the Lean zlib decoder. Empty files, directories and links remain
distinct. No affinity conversion, alias substitution or default is applied.

The [kernel-checked theorems](../../../Silmaril/Formats/Sqlite/Sqlar/Native/Thms.lean)
connect the following observations.

| Boundary | Result |
|---|---|
| Cursor | `scan_iff` characterizes a bounded sequence of successful steps, UTF-8 record decodes and EOF. No prefix is accepted. |
| Catalog | `catalog_selected` identifies the SQLAR table and automatic index in the decoded schema. |
| Claimed pages | `separated_page` proves each supplied claim is in bounds, unreserved and occurs once. |
| Storage values | `row_columns`, `row_inverse` and `member_roundtrip` preserve all five slots and recover a bounded valid member. |
| Image | `read_iff` characterizes success by `Source` and projection. `read_projection` gives a valid archive sorted by name whose five-column records are a permutation of the entire cursor result. |
| Other objects | `same_rows` gives identical results for admitted sources with identical SQLAR slots in cursor order. It also covers projection failure. |
| Listing | `native_listing` composes projection, selected output lines and empty database and filesystem effects. |

## Admission and trust

The exact executable predicates are `supported`, `catalog?`, `separated`
and `project?`. The current profile requires all of the following.

- An exclusively controlled, quiescent Linux main file. The driver checks
  the final path with lstat, requires a regular file with one hard link,
  checks the size, and rejects journal, WAL and SHM sidecars before and
  after reading. The containing directories and the file must remain
  stable. These checks provide no locking or recovery.
- At most 64 MiB, a valid `File.parse?` header, a current header page
  count equal to the physical count, read/write versions 1, schema format
  4, UTF-8, no auto-vacuum, zero reserved bytes and a valid freelist of
  at most 1024 pages.
- At most 1024 archive members. The CLI and `Native.read?` also budget
  1024 catalog rows, including automatic indexes. Library callers can supply
  a different finite budget with `Native.readWithCatalogLimit? maxObjects bytes`.
  Choose it with care because the reader retains the catalog and checks
  name uniqueness pairwise. `scanRows_iff` requires EOF even at the budget.
  `readWithCatalogLimit_iff` characterizes success and
  `readWithCatalogLimit_mono` preserves the exact archive when the budget
  increases. All other checks stay in force.
- The shared cursor enforces page layout,
  signed rowid order, uniform depth, overflow and record checks. Its
  limits are 20 levels, 1048576 claimed pages, 16 MiB + 8192 bytes per
  record and 8192 bytes per record header.
- Only tables and indexes with distinct case-folded names and roots
  greater than 1. Table names equal their owner. Names and owners are
  nonempty and NUL-free. Text DDL is nonempty and NUL-free. NULL SQL is
  allowed for automatic indexes. Exactly two objects belong to SQLAR,
  the table `sqlar` and the NULL-DDL index `sqlite_autoindex_sqlar_1`.
  The unquoted reference DDL tokens must match, allowing ASCII case,
  spaces, tabs, CR, LF and line comments. Views, triggers, virtual tables
  with root 0 and additional SQLAR indexes are outside the profile.
- At most 16 MiB total decoded file data. Each compressed BLOB is limited
  to **16 KiB of encoded input** before inflation. Raw BLOBs have no such
  smaller limit. This is a conservative input cap pending a decoder with
  a checked output budget. It gives no formal heap or execution-time bound.

The host reads the **whole image** into memory. The only table trees
traversed and records interpreted are the catalog and SQLAR. This permits
unrelated tables with arbitrary values, including WITHOUT ROWID tables
and TEXT that the UTF-8 record decoder could not interpret.

The [ownership bitmap](../../../Silmaril/Formats/Sqlite/Integrity/Ownership/Defs.lean)
receives all pages claimed by the two cursors, the freelist, the automatic
index root and every other root. Overflow pages are grouped with their
owning cursor. Only the bitmap's `neverUsed` diagnostic is tolerated.
This detects a foreign root aliasing an archive child, for example.
Unvisited descendants, index entries, unrelated DDL semantics, orphan
pages and aliases originating in unvisited descendants are outside the
check. A successful read does **not** certify global integrity. Agreement
with a SQL query assumes a well-formed SQLite image with consistent
indexes and global ownership. The default adapter runs SQLite's integrity
check and may reject images this reader accepts.

## Refinement boundaries

The proof begins with the public cursor and record operations and the
cursor's reported page set. Equivalence of those operations to SQLite's
file semantics remains a separate obligation. A shared B-tree Wire model
can refine `Scanned` by proving complete traversal and page claims against
its tree and overflow relation. It need not change the SQLAR projection.

The [driver](../../../tools/sqlar-lean/SqlarLean.lean) also has two narrower
refinement opportunities.

1. Move the conversion from `Cli.Matches` to a typed request out of the
   driver. Prove that either grammar selects at most one operation, that
   native success implies list, and that the two meanings of `-n` reach
   the intended request. Grammar well-formedness alone does not prove
   this translation.
2. Specify a trace from requests and snapshots to stdout, stderr, exit
   status and host actions. For edits, prove that replaying the serialized
   keys and compression choices against the retained snapshot implements
   `Edit.apply`, with rollback before commit. For extraction, relate
   descriptor-relative exclusive creations and metadata updates to
   `install` under freshness, including partial failures.

Native listing removes runtime SQLite, Python and libz from the read path.
The other operations still rely on the existing interpreter. Actual file
reads, stability, process I/O, compilation and the runtime remain trusted.

## Reproduce

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.Native.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [matrix](../../../tests/formats/sqlar/check.py) runs native listing with
an unusable subprocess PATH, compares both dialects to the default reader
and [pinned references](../../../tests/formats/sqlar/reference.sh), and
checks that the input files stay unchanged. It includes relocated roots,
interior catalog and archive pages, overflow, unrelated tables, raw and
compressed data, codec failures, sidecars, schema errors and overlapping
page claims. Shell comparisons allow differences in listing order. The
references can list malformed payloads without decoding them, so codec
error comparisons use SQLite's `sqlar_uncompress` and the checked reader.
