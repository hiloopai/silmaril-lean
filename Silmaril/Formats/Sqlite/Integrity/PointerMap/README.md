# Whole-image pointer-map evidence

`Silmaril.Formats.Sqlite.Integrity.PointerMap.checkClaims image claims edges`
returns `Except Problem Unit`. Use a parsed `File.Image`, a complete
`Ownership.Claims` and a function from each claimed tree root to its
parent/child edges. This opt-in check applies when `Ownership.classify`
returns `.unsupported .pointerMapEntries`. All other classifier outcomes
are preserved inside `.error (.classification prior)`, including `.owned`
for an ordinary file. The existing classifier and integrity verdicts are
unchanged.

## Producing the evidence

* Include schema root 1 and every live table and index root. The largest
  root must equal the header field at offset 52.
* Retain each interior page number and all its immediate children, including
  the rightmost child. In parent-before-child traversal order, emit an
  `Edge` for each child. The flat claim's non-root page list can be in a
  different order. A sorted page list alone loses the parent information.
* Supply every nonempty `Ownership.ChainClaim` with the **page** holding
  the spilling cell and the chain pages in forward order. The first page
  points back to the cell page. Each subsequent page points to its predecessor.
* Include the existing parsed freelist claim. The check compares it with
  `File.freelist?` on the same image. Each trunk and leaf has the free
  kind and parent zero. Each root other than page 1 has the root kind and
  parent zero.

The implementation reuses `File.pointerEntry?`, including its placement,
kind and parent checks. The expected list has one placeholder for page 1,
which has no stored entry. Map pages and the lock page are reserved.
No new b-tree, overflow, freelist or pointer-map byte reader is introduced.

## What success establishes

[Theorems](Thms.lean) give `checkClaims_ok_iff` for [Agrees](Defs.lean).
It includes admitted auto-vacuum geometry, exact ownership, parsed freelist
agreement, edge and chain conditions, largest-root agreement and agreement
with each expected pointer-map entry. `pages_perm` connects the expected
items to the submitted claims. `Agrees.partition` gives exactly one item
per unreserved page. `Agrees.entry_read` gives a successful matching read
at every such page other than page 1.

**Callers must independently establish that the header, roots, forward
edges and overflow chains come from the same image.** Deriving parents
from the pointer map itself would make the comparison circular. No theorem
here establishes catalog completeness, forward links, tree layout, logical
index consistency, an integrity pragma verdict or permission to rebuild.
Evidence failures can reflect an incomplete caller traversal. A refused
entry read carries `none`. The checker reports the first discrepancy and
makes no claim about SQLite diagnostic order or parity.

Work is finite. The reference link checks use list permutations and
prefix membership and can be quadratic per tree. Apply caller resource
limits before materializing large inputs.

## Verification

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks'
```

[Checks](Checks.lean) uses the existing
[32-page stock incremental-auto-vacuum fixture](../Ownership/data/README.md).
It exercises the classifier gap and a positive pointer-map check, then
varies the supplied claims and edges. The database bytes remain unchanged.

The [pinned SQLite 3.54.1 source](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
checks kind and parent in `checkPtrmap` (83467–83489), free and continuation
pages in `checkList` (83519–83547), children and first overflow pages in
`checkTreePage` (83728–83798), and the largest root and root entries
in `sqlite3BtreeIntegrityCheck` (84005–84032). This API only accepts
whole-image claims. See also the [SQLite file format](https://sqlite.org/fileformat2.html#ptrmap).
