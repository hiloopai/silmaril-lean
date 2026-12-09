# Packed SQLite table catalogs

Import `Silmaril.Formats.Sqlite.File.LeafCatalog.Defs` for the pure codec.
The declarations below live in `Silmaril.Formats.Sqlite.File.LeafCatalog`.

| API | Contract |
| --- | --- |
| `schema? name root columns` | Build an `Integrity.SchemaRow` for the quoted STRICT dialect below. |
| `columns? schema` | Recover ordered column declarations only if the whole schema row agrees. |
| `decode bytes` | Return `Except Error Snapshot`. `open? bytes` discards the diagnostic. |
| `encode snapshot` | Return `Except Error Bytes` after reopening the complete image. |
| `snapshot.database` | Supply `Vdbe.Database` with user tables at slot 0 and their physical roots. |

`Snapshot.tables` is a list of `Integrity.SchemaRow × Vdbe.Table`.
Build a table with `BTree.Query.ReadModel.ofList` from sorted
`Int × List Sqlite.Value` entries. `Snapshot.metadata` defaults to the
original sample's header words. [The readback theorem](Thms.lean) compares
the metadata, every schema field including SQL, and the ordered rowids and
values. `ReadModel.get_eq` fixes point lookup from those entries. The theorem
is relative to the Lean reader. It makes no completeness or SQLite
equivalence claim.

## Admitted images

- Initialized UTF-8 format 4, rollback read/write versions 1/1, 512-byte
  pages. Page 1 holds the schema. For N tables, schema rowids are 1 through
  N and the corresponding roots are 2 through N+1, in order. No page may
  be shared, skipped or left over. Stable logical IDs must be mapped to
  these physical roots by the caller. An empty catalog occupies one page.
- Each page is a packed table leaf. `TableLeaf.read?` checks cell extents
  and strictly increasing signed keys. `BTree.LeafWrite.encode` checks
  capacity. Records must fit locally within 477 bytes and each whole leaf
  must fit including pointers and headers. The schema leaf has 100 fewer
  bytes available than a data leaf.
- The entire file header must match `File.Write.headerFor` at the physical
  page count. The change counter and its validity word, schema cookie, user
  version, application ID and SQLite writer version survive repacking.
  Unallocated leaf bytes, cell positions and serial widths may change.
- Only ordinary STRICT rowid tables with the exact generated SQL spelling
  are admitted, plus the existing [unquoted sample](../../IntTable/Defs.lean).
  The declaration below illustrates the spacing, quoting and constraint order.

```sql
CREATE TABLE "items"("id" INTEGER PRIMARY KEY, "name" TEXT NOT NULL, "v" ANY) STRICT
```

Names match `[A-Za-z_][A-Za-z0-9_]*` and must be distinct ignoring ASCII
case within their scope. Table names beginning with `sqlite_` are reserved.
Each `Column` has a name, a `Silmaril.SQLite.Relational.StrictType`
(INT, INTEGER, REAL, TEXT, BLOB or ANY), and optional `rowidAlias` and
`notNull` flags. At most one INTEGER column may alias the rowid. Its logical
value must equal the signed 64-bit key, and its disk slot must be NULL.
The other columns must already satisfy their declared type and nullability.
The codec performs no SQL input coercion.

TEXT requires valid UTF-8 and can contain NUL. BLOB preserves bytes. REAL
preserves binary64 bits and rejects NaNs. An integer in a REAL column is
accepted only in the signed 48-bit range used by SQLite's compact integral
REAL representation. ANY preserves the original storage class.

## Failure and file publication

Other SQL spellings, non-STRICT tables, indexes, views, triggers,
collations, defaults, other constraints, generated columns and WITHOUT
ROWID are outside the profile. So are zero-byte files, stale or trailing
pages, interior or overflow pages, freeblocks, fragments, freelists,
reserved bytes, nonzero cache-size hints, auto-vacuum and WAL.

A failed decode must never be treated as an empty database. Encode errors
return no bytes. This module neither opens paths nor writes in place.
It cannot detect sidecar files or recover a hot journal. A caller must
establish exclusive access to a consistent snapshot, manage counters and
writer metadata on edits, and publish the result safely. There is no locking,
atomic replacement, sync or crash-recovery guarantee. Multiple connections,
ATTACH/DETACH and VFS switching are outside scope.

## Verification

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.LeafCatalog.Thms \
  +Silmaril.Formats.Sqlite.File.LeafCatalog.Tests \
  +Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Spec.Thms
```

[Tests.lean](Tests.lean) exercises the legacy writer and reader, a three-table
catalog, record boundaries, damaged files and rejected logical rows. To
independently check a repacked image from SQLite on Linux x86-64, run the
following in a subshell at the checkout root after building.

```sh
(
set -eu
oracle="$PWD/corpus/elf/sqlite/x86_64"
(cd "$oracle" && sha256sum -c SHA256SUMS)
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
ln -s "$oracle/libsqlite3.so" "$d/libsqlite3.so.0"
sql() { LD_LIBRARY_PATH="$d" "$oracle/sqlite3" -batch -bail -init /dev/null "$@"; }
sql "$d/in.db" <<'SQL'
PRAGMA page_size=512;
PRAGMA auto_vacuum=0;
CREATE TABLE "a"("id" INTEGER PRIMARY KEY, "v" TEXT) STRICT;
CREATE TABLE "b"("v" REAL) STRICT;
INSERT INTO a VALUES(-1,'λ');
INSERT INTO b VALUES(2.0);
SQL
cat >"$d/Check.lean" <<'LEAN'
module
import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
meta import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
open Silmaril.Formats.Sqlite.File.LeafCatalog
public def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw (IO.userError "expected two scratch paths")
  let input ← IO.FS.readBinFile src
  match (decode ⟨input⟩).bind encode with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b => IO.FS.writeBinFile dst b.data
LEAN
lake env lean --run "$d/Check.lean" "$d/in.db" "$d/out.db"
for db in in out; do
  test "$(sql -readonly "$d/$db.db" 'PRAGMA integrity_check')" = ok
  sql -readonly "$d/$db.db" 'SELECT rowid,* FROM sqlite_schema ORDER BY rowid;
    SELECT rowid,id,typeof(v),hex(v) FROM a;
    SELECT rowid,typeof(v),v FROM b;' > "$d/$db.txt"
done
cmp "$d/in.txt" "$d/out.txt"
)
```

The [SQLite file format](https://sqlite.org/fileformat.html),
[STRICT tables](https://sqlite.org/stricttables.html) and
[REAL affinity](https://sqlite.org/datatype3.html#type_affinity) specify the
relevant conventions. SQLite is used only as a test oracle.
