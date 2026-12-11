# Checking an annotated tree against one SQLite image

[SQLite file format §§1.6–1.7](https://www.sqlite.org/fileformat.html#b_tree_pages)
specifies the local cell layout and chained overflow content.

`ImagePageAt` uses the same image for the addressed page, its
[local wire profile](../../Wire/Local), and every
[overflow read](../../../Integrity/Overflow). The slot relation preserves
both cell spans, the left child, the rowid and any payload. It compares the
end offset and first overflow ID across the two readers. Payload bytes in
the annotation and chain include the local part. Chain pages retain link
order.

`imageEvidence?_iff` is exact for this page relation. Local layout implies
at least 480 usable bytes and supplies the positive overflow capacity needed
by the proof. `checkImage_iff` decides the [rooted relation](..) on a
supplied assembly using its canonical footprint. `Assembles.image_unique`
fixes the full annotated tree and covered set. `image_functional` lets
narrower recognizer profiles and fixed projections inherit uniqueness.

The input is an immutable `File.Image`. File-header parsing and selection
of a transaction-visible snapshot are separate. No theorem says the partial
wire assembler finds a candidate or always passes this stricter check.
Replay materializes complete payloads without a caller budget. Use it for
reference checks on controlled inputs. The check enforces disjoint ownership
within one root. Whole-file ownership, reserved addresses in the rest of a
chain, balance, key order and schema roles require their own checks.
[Ordered tables](../../Query/Ordered/Thms.lean) and
[integer/NULL indices](../../Query/Index/Thms.lean) use additional
WholeImage evidence. These are pure conformance statements.

Run `lake build --wfail +Silmaril.Formats.Sqlite.BTree.Rooted.Image.Checks`.
The checks replay catalog, table, index and WITHOUT ROWID roots. Mutating
one overflow content byte invalidates the original candidate.
