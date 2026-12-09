# Replace one existing SQLite BLOB

`RowUpdate.prepare? source ⟨rowid, expected, replacement⟩` returns an optional
plan. `plan.apply? current` compares the **entire** current byte string with
the admitted input before returning an optional new byte string. A failure at
either step yields no candidate, including a failed comparison on a later page.

The caller supplies a clean, quiescent main file with no hot journal. This is
a pure transformation for one writer. Page one stays byte-for-byte unchanged,
including the change counter. A caller cannot safely write the candidate over
a live database. Locking, cache invalidation, journal recovery, WAL, durable
publication and concurrent compare-and-swap are outside this interface.

## Admission

The only accepted stored SQL is `CREATE TABLE t(id INTEGER PRIMARY KEY, v BLOB)`.
The sole catalog row must have key 1, type `table`, both names `t` and root 2.
Matching the whole SQL and exhausting the catalog excludes additional constraints,
indexes, triggers, views and foreign keys in either direction. Equivalent DDL
with different spelling can be refused.

* UTF-8, schema format 4, rollback format versions 1, authoritative page
  count equal to physical length, at most 1024 pages of 512–4096 bytes,
  no reserved bytes, auto-vacuum or freelist.
* One catalog leaf. One table leaf or an interior root above leaves. The
  [cursor](../../BTree/Rowid/Defs.lean) checks the complete table and its
  overflow chains. Page one cannot belong to the table. The number of tree
  and overflow pages plus the catalog must equal the file page count.
* Records have canonical headers up to 32 bytes and at most 65536 bytes
  total. Each table row has a NULL rowid-alias slot and a BLOB. Only an
  existing signed 64-bit key with an exact nonempty BLOB preimage qualifies.
  Replacement length must be identical. No serial type or rowid changes.

The [physical layer](Physical/Defs.lean) splits a field at the existing
[SQLite payload boundaries](https://sqlite.org/fileformat2.html#b_tree_pages).
It has no schema authority. The [effect theorem](Thms.lean) establishes
the complete preimage, length and preservation outside the planned spans.
The selection of those spans and agreement with SQL are tested empirically.

## Reproduce on Linux x86-64

From the repository root run

```sh
python3 tests/formats/sqlite-row-update/check.py
```

The test builds the Lean modules with warnings fatal and verifies the
[SHA-256 pins](../../../../../corpus/elf/sqlite/x86_64/SHA256SUMS) of the
SQLite 3.54.1 shell and library. SQLite creates the initial fixtures.
Only expected successes accepted by Lean go to the oracle. Separate processes
check the input, apply SQL UPDATE to a reference copy, and reopen each result
for all rows and `PRAGMA integrity_check`. For these fixtures every page after page one
must match the reference exactly. The candidate keeps the original page one
and must differ at exactly as many positions as the field has changed bytes.
Refusals must leave both inputs unchanged and produce no file.
