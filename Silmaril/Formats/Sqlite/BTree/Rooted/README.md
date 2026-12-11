# From a covered set of page IDs to an annotated tree

[SQLite file format §§1.6–1.7](https://www.sqlite.org/fileformat.html#b_tree_pages)
specifies ordered child pointers and overflow chains. `Wire.Tree.PhysicalTree`
already retains both page IDs and annotations. `PhysicalTree.pages` lists
B-tree pages in preorder. `footprint` appends the overflow pages, ordered by
preorder page, cell and chain link. `Assembles` gives the root and the exact
set of those IDs. Unrelated database pages may belong to other roots.

* `Layout` is decidable on a candidate. It checks the root, family, ordered
  links, cell roles, overflow attachments, canonical claims, one-based IDs
  and disjoint ownership within the root. `linksOk_iff` specifies the
  recursive check. A claim's list order is significant.
* `atPage n p` must justify the full evidence at that ID, including local
  spans, the payload split, overflow link reads and exact bytes. The page
  source, bounds, geometry, interpretation and role are parameters of this
  relation. Layout alone cannot authenticate the bytes.
* `Assembles.eq_of_agree` proves equality of the complete annotated
  assemblies and extensional equality of the covered sets. It needs
  agreement only at shared IDs, including their reconstructed payloads.
  `eq_of_equiv` specializes this result to a common deterministic decoder
  and pointwise equal full-page observations. Matching page contents at
  different IDs or matching only the bytes local to the B-tree pages
  cannot supply that premise.
* Equality projects through `Assembly.entries` to the same
  [query observations](../Query/Assembly) at fixed encoding, key and
  comparator. Logical equality under page relocation can instead use
  those observations directly.

The check does not establish equal leaf depth, order, schema meaning,
global ownership, or correctness of the partial wire assembler. The
[whole-image profile](../../Integrity/WholeImage) checks additional layout
and order conditions. The [table walker](../../Integrity/Tree) has a
soundness and completeness theorem in its narrower profile. No persistence
or host effects are modeled here.

Run `lake build --wfail +Silmaril.Formats.Sqlite.BTree.Rooted.Checks`.
