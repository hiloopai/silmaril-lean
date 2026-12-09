# WITHOUT ROWID primary-index scan

This slice owns the storage cursor for a single `WITHOUT ROWID` primary table
root.  SQLite stores that table as an index b-tree (page types 2 and 10), so
both leaves and interior cells carry record payloads.  The scanner in
`Defs.lean`:

- admits clean immutable main images: rollback journal, authoritative page
  count, UTF-8, no auto-vacuum, empty freelist, no WAL/recovery state;
- follows a uniform-depth index b-tree to `Tree.maxLevels` (20 levels), with a
  page budget bounded by the header page count;
- reads index leaf and index interior payloads with the shared overflow rules;
- decodes payload records as SQLite records and includes interior-cell records
  in the in-order stream;
- checks local cell bounds/disjointness, child page bounds and root-local
  ownership (`btree pages ++ overflow pages` are in range and noduplicated);
- does **not** certify SQLite key order.

Key-order validation is intentionally absent: SQLite comparison over records
requires admitted affinity, collation, sort direction and encoding semantics.
Downstream users must keep order-sensitive admission explicit until a comparator
covers the relevant domain.

## Stream contract for catalog follow-up

`Stream` is root-tagged and contains `PhysicalRecord`s with page, cell origin,
cell offset, overflow pages and `valuesPhysical`.  It never invents a rowid.

Catalog admission supplies a `Projection`:

- `physicalToDeclared`: physical payload slot -> declared column ordinal;
- `primaryKeyDeclared`: declared PRIMARY KEY columns in declared PK order;
- `primaryKeyPhysical`: physical payload slots for that PRIMARY KEY tuple.

`identifyStream?` produces `IdentifiedRecord`s with an explicit `primaryKey :
List Value`, the original physical values and `(declared column, value)` pairs.
A projection failure is an admission failure, not a storage corruption verdict.

## Next adapter slice

The next patch should stay above this cursor and add catalog admission plus a
read-only adapter:

1. Parse/admit ordinary non-STRICT `WITHOUT ROWID` table catalog rows, including
   physical-vs-declared column projection and PRIMARY KEY tuple slots.
2. Reject rowid aliases (`rowid`, `_rowid_`, `oid`) for admitted `WITHOUT ROWID`
   tables; identities are PRIMARY KEY tuples only.
3. Expose read-only single-table `SELECT` over admitted streams, with explicit
   projection from declared columns to physical slots.
4. Keep `LIMIT` support separate from ordering: natural scan order may be used
   only as the cursor's physical traversal order unless/until a supported SQLite
   comparator certifies key order for the admitted affinity/collation/sort and
   encoding domain.
5. Continue to exclude writes, arbitrary secondary indexes, locks, WAL/recovery
   and full integrity claims.
