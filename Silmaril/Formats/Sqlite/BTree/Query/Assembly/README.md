# Point reads over SQLite assemblies

The [file format](https://www.sqlite.org/fileformat.html#b_tree_pages)
distinguishes rowid separators from index interior records. Both leaf and
interior index payloads can spill. The wire assembler follows the links and
exposes complete payloads in traversal order. `pageEntries?` gives a local
view of those same cells after reconstruction. `tableEntries?` drops only
separators and rejects index entries. `indexEntries?_slots` accounts for
every complete index record by position.

## Commuting point read

| Concrete snapshot | Abstract observation |
| --- | --- |
| File slot and root → `File.parse?` → `assembleImage` | Decode complete records in the header encoding → `RepresentsTable` |
| `readDatabase` → existing `Vdbe.Table` → six-instruction `pointProgram` | Valid `Semantics.BTree.Tree.lookup?` → stored column |
| `pointResult` | Miss, or one value with NULL for an absent column |

`Machine.SQLite.BTree.pointProgram_payload` first proves agreement with
selecting the first matching payload before decoding. `pointProgram_tree`
uses the existing inclusive-fence lookup theorem to close the square.
A strictly increasing decoded sequence admits an abstract tree. Its shape
can differ from the physical layout. The proof assumes successful file
parsing, bounded assembly and full table decoding. The VM reads a materialized
snapshot. It does not descend through physical separators during SeekRowid.

## Checked UTF-8 tables

[Ordered/Thms](../Ordered/Thms.lean) connects the existing WholeImage
profile to these observations. Its separator rule permits equality with
the row on the left. The row subsequence is strictly increasing.
`tableEntries?_of_cells` shows that WholeImage's UTF-8 cells project to
the same rowids and records without dropping any cell.
`Machine.SQLite.BTree.pointProgram_snapshot` obtains one valid abstract
tree for every key and column from a checked snapshot, a read tree on
that image and successful table-cell decoding. It does not infer a table
name, column metadata or catalog membership from a root number.

Run `lake build --wfail +Silmaril.Machine.SQLite.BTree.Ordered.Checks`.

## Further refinement

1. Relate the assembler to [rooted page evidence](../../Rooted), including child order,
   signed separator bounds, equal leaf depth and unique overflow ownership.
   The executable assembler uses partial recursion. Its success is a premise
   here. `Integrity.Tree` already covers a narrower local-payload profile.
2. Bind file slots, roots and stored columns to the resolved catalog. Use
   `PageDatabase.Table` and the relational schema projection for rowid aliases,
   defaults and typed rows. Strict Unicode decoding can fail on valid storage
   bytes. The VM's NULL fallback does not implement SQL defaults.
3. Bind `RepresentsIndex` to complete key and locator projections with
   schema-specific directions, collations and comparator laws. Check owner
   correspondence and WITHOUT ROWID permutations separately. The relation
   specifies strict pairwise order without asserting comparator lawfulness.
4. Lift Rewind/Next scans, range seeks and index-to-table reads to the
   shared catalog and disjoint-root database model. Preserve multiplicity.
   Establish transaction-visible snapshots separately from immutable reads.

This adapter erases assembly errors to absence and leaves the CLI, native
routing and existing admission profiles unchanged. It makes no host, WAL,
crash recovery, or SQLite C execution claim.

Run `lake build --wfail +Silmaril.Machine.SQLite.BTree.Assembly.Checks`.
The checks use the existing [indexed](../../../Integrity/Interior/data)
and [signed overflow](../../Rowid/data) SQLite files.
