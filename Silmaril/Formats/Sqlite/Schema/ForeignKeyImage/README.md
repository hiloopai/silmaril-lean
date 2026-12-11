# Reading the integer FK profile from a closed SQLite image

Import [ForeignKeyImage.Thms](Thms.lean) and use the namespace
`Silmaril.Formats.Sqlite.Schema.ForeignKeyImage`. [Definitions](Defs.lean)

1. Obtain a snapshot with [WholeImage.read](../../Integrity/WholeImage/README.md).
   Keep any physical error, including resource limits.
2. Call `inspect? snapshot schema` with the candidate resolved metadata.
   `none` declines the profile. Keep the snapshot on refusal.
3. On `some b`, use `b.ready` with `b.db`. Check
   `IntegerWrites.fk.holds b.db.snapshot.tables b.db.c` separately.
   An admitted store can contain orphans.

## What is bound to the image

The only supported main catalog consists of two ordinary tables, in either
physical order. Both names must equal their owners. Each record names the
root of its attached table tree. The roots are distinct and greater than 1.
The consumer orders the objects by the fixed binary names `c`, `p` and
passes their entire SQL texts to
[ForeignKeySource.declarations?](../../../../Semantics/SQLite/Relational/Schema/ForeignKeySource/README.md).
There are 50 exact statement pairs. A third object, including an automatic
index with NULL SQL, precludes admission. No row is filtered.

[BoundWrites.prepare?](../../../../Semantics/SQLite/Relational/ForeignKey/BoundWrites/Defs.lean)
checks the supplied metadata for the supported STRICT INTEGER columns,
explicit reference `c(k) → p(id)`, and named rowid alias. Each child cell
must have a signed rowid and exactly one integer or NULL slot. Each parent
cell must have a signed rowid and exactly one NULL slot. Its logical key
is the rowid. Both populations go through `CheckedTable.check` with their
row identities, order and duplicate child keys preserved.

| Theorem | Guarantee |
| --- | --- |
| `Catalog.provenance`, `Catalog.coverage` | All three assemblies come from the parsed image. The ordered cells and name/SQL pairs are permutations of the complete decoded catalog. |
| `inspect_iff`, `inspect_of_source`, `wrong_count` | Admission is equivalent to evidence of the binding. Checked populations, a recognized catalog and admissible metadata suffice. Other catalog sizes are refused. |
| `Bound.populations` | A position-by-position relation covers the entire cell list of each selected tree and the corresponding editor rows. |
| `Bound.source`, `Bound.unique`, `Bound.cache_iff` | A snapshot fixes the executor configuration and store even across different accepted metadata. A cached configuration needs the identical source and absent default. |
| `Bound.write_of`, `Bound.satisfaction_iff` | The recognized policy selects exactly the existing editor, including refusals. Satisfaction uses the bound comparator and exempts NULL children. |
| `Bound.zero_tracks_iff`, `Bound.commit_holds` | Zero counters track exactly a satisfied initial store. Starting there with enforcement enabled, a successful sequence of modeled writes and commit ends with a satisfied FK. |

## Boundaries

Image identity and catalog coverage are relative to the shared readers.
The caller is responsible for immutable, sidecar-free rollback-format bytes.
Reader termination and byte-level fidelity remain assumptions. The schema
argument is checked for compatibility with this profile. Its origin and
unrelated metadata are outside the proof. Connection settings and history
cannot be recovered from the file.

No SQL parser, general affinity or collation model, trigger scheduler,
SQLite bytecode refinement or file writer is supplied. The next step
toward broader coverage is to bind existing multi-column declarations
and their ordered key positions to decoded catalog evidence.

## Reproduce

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Thms
bash tools/sqlite-foreign-key/check.sh
```

The [suite](../../../../../tools/sqlite-foreign-key/check.sh) hash-checks the
vendored [SQLite 3.54.1](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76)
amalgamation and runs with both build defaults for foreign keys. It needs
Linux and CPython 3.11+ with SQLite deserialization and dynamic linking.
The [driver](../../../../../tools/sqlite-foreign-key/ImageVectors.lean)
reads closed fixtures. The [oracle](../../../../../tools/sqlite-foreign-key/check.py)
runs each transaction on a separate in-memory copy with enforcement on
and forced deferral off. Only post-edit row order is normalized.

Per build, 51 clean images exercise all 50 policies and reverse creation
order for a fixed policy. Each has duplicate keys, repeated NULLs, a negative
child rowid and both signed 64-bit extremes. Three probes compare orphan
insertion, parent deletion and parent update at the statement and commit
boundaries. An image seeded with enforcement off passes
[`integrity_check`](https://sqlite.org/pragma.html#pragma_integrity_check)
but fails [`foreign_key_check`](https://sqlite.org/pragma.html#pragma_foreign_key_check).
It is inspected without assuming tracking. The five refusal controls are
valid SQLite databases with alternate spacing, a missing table, an extra
table, a NULL-SQL index or a rootless view. The last stops at physical
admission. The other four stop at profile admission.
