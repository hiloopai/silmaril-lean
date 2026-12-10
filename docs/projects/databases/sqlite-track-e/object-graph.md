# SQLite concrete object graph

Import `Silmaril.Machine.SQLite.GlobalState.ObjectGraph` for the pointer and
object relation. A `Snapshot` pairs the landed indexed typed store with the
shared Allocator and Handle resource state, locations, and selected roots.
`Snapshot.node` returns the typed fields, lifecycle state and location of a
resident object. `Snapshot.pointerTo` gives its address-bearing pointer.
`Snapshot.Resolves` checks a supplied pointer against a typed `LocalId`.
`Snapshot.follow` reads a selected `Field`, and `Snapshot.Edge` checks an
observed concrete source pointer and field value. [Public import][import] ·
[Definitions][defs] · [Theorems][thms] · [Global state handoff][handoff]

## Source coverage

The reference is SQLite **3.54.1** at Fossil check-in
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
The official amalgamation ZIP has SHA-256
`0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`.
The links below refer to that source or its generated C API.
[Release and source pin](object-structs.md#source-pin)

| Selected pointer slots | SQLite source |
| --- | --- |
| Selected native connection, statement, blob and backup handle slots | [API types][api] · [Connection allocation][open] · [Vdbe allocation and insertion][vdbe] · [Incrblob][blob] · [Backup initialization][backup] |
| `sqlite3.pVfs`, `pVdbe`, `aDb[i].pBt`, `Vdbe.db`, `pVNext`, and a B-tree cursor's `pBtree` through `apCsr[i]` | [Connection][connection] · [Backend slot][db] · [Vdbe][stmts] · [Cursor placement][cursor] · [BtCursor][btcursor] |
| `Incrblob.db` and `pStmt`, public backup's source/destination connections and B-trees, and attached `pNext` | [Blob fields][blob] · [Backup fields][backupfields] · [Backup attach][attach] |
| `Btree.db` and `Btree.pBt->pPager` in the landed nonshared projection | [Btree and BtShared][btree] |
| `Pager.pVfs`, `pBackup`, and the cache and three file slots | [Pager fields][pager] · [Pager allocation and placement][layout] |
| Default VFS root `vfsList` and registry `pNext` | [Registry][registry] · [Built-in static descriptors][static] |

Optional fields use `some none` for a null value. Outer `none` covers a
missing source node, an absent slot, or an unresolved non-null target.
For example, an out-of-range backend slot is absent, while a present
backend can have null `pBt`. `Snapshot.Represents` requires selected
non-null slots to resolve. Several slots can resolve to one object,
including the registry root and a connection or Pager's selected VFS.
File-handle storage exists even when its methods are unset. The file
object, its allocation, and the Unix descriptor `unixFile.h` are distinct.
`UnixFd` is a scalar OS observation type. It supplies no graph node,
allocation identity or OS transition. [File API][file] · [Unix file][unix]

## Internal roots and lifetime keys

The native DB, statement, blob and backup handles use `.connection`,
`.statement`, `.blob` and `.backup`, respectively. A `LocalId kind` has
a `.tagged` lifetime key in `Snapshot.resources.objectHistory`.
`Snapshot.node_iff` recovers the exact history entry and typed fields
from a resident node. `Snapshot.Represents.payload` relates the statement
and blob connection fields and both backup participant fields to their
Handle metadata.

`Roots.handles` supplies selected native slots and `Roots.vfs` supplies
the registry order. Both describe the internal snapshot. Traversal
through these roots establishes internal reachability only. Public
publication, binding roles, and API admission have separate criteria.

## Storage and lifetime boundary

- `AllocationId.heap` carries the resource store's allocation token.
  `AllocationId.static` supports resident storage such as built-in VFS
  descriptors. Each heap token names one allocation lifetime. A snapshot
  projects the usable extent from a live allocator entry and obtains its
  abstract base from the layout supplier. Object IDs are the existing
  kind-tagged `LocalId`s and can share a backing token.
- Addresses and byte offsets use natural numbers. Zero is reserved and
  `addressLimit` is exclusive for byte addresses. Lookup checks a nonempty
  backing extent and object extent, containment, positive alignment and
  start-address alignment. `Represents` requires simultaneously observed
  backing ranges to be disjoint and tracked object ranges within one
  backing allocation to be disjoint. These premises give
  `Snapshot.node_address_unique`, including across object kinds.
- `PagerLayout` requires one heap allocation with the Pager at its base
  and the PCache, main file, subjournal and journal in source order.
  Sizes, alignment and any gaps come from the layout supplier. The
  containment concerns the five selected typed extents, with space
  available for the other bytes in the source allocation. Exact
  `sizeof`, padding, pointer representation and C ABI refinement are
  outside this profile. [Pager allocation and placement][layout]
- A zombie connection still has storage and its recorded `.zombie` state.
  Handle admission and release use the existing guards. An object
  tombstone yields no node. The same machine address can recur under a
  fresh allocation token, while pointers carrying the retired token
  resolve nowhere, including at the replacement object. This profile
  covers allocation reuse and assumes a tracked start offset is not
  reassigned to a new object during one backing allocation lifetime.
  Static storage is resident for the modeled lifetime. [Allocator
  contract](allocator-resources.md) · [Handle contract](handle-resources.md)

`Snapshot.node_observations` composes a successful node lookup with the
landed flat payload, the resource state erasure, and the indexed kind
erasure. `Snapshot.edge_observations` recovers the flat source payload
and the erased target kind from a concrete non-null edge.
`Snapshot.edge_of_field` gives the converse for selected slots in a
represented snapshot. `Snapshot.registered` relates the ordered graph
roots to the Handle default-borrow premise.

The relation is a snapshot contract. A native refinement would have
to supply and preserve the layout and resource agreement from C
execution. Cache slot recycling, VFS and OS behavior, and composition of
component transitions are separate work. [Architecture](architecture.md)

## Replay

```bash
set -euo pipefail
root=Silmaril.Machine.SQLite.GlobalState.ObjectGraph
lake build --wfail +"$root".Checks
lake env lean -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Machine/SQLite/GlobalState/ObjectGraph/Checks.lean
make check CHECK_TARGETS=+"$root".Checks
for module in "$root" "$root".{Defs,Thms,Checks} \
    Silmaril.Proofs.Machine.SQLite.GlobalState.ObjectGraph.Laws; do
  SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

[import]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph.lean
[defs]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph/Defs.lean
[thms]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph/Thms.lean
[handoff]: https://github.com/hiloopai/silmaril-lean/pull/4235
[api]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h
[open]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L191801-L191840
[vdbe]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeaux.c#L25-L43
[blob]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeblob.c#L20-L36
[backup]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84529-L84611
[connection]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/sqliteInt.h#L1699-L1706
[db]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/sqliteInt.h#L1511-L1547
[stmts]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeInt.h#L458-L536
[cursor]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbe.c#L253-L320
[btcursor]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/btreeInt.h#L531-L559
[backupfields]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84409-L84452
[attach]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84694-L84709
[btree]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/btreeInt.h#L345-L460
[pager]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L59578-L59674
[layout]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L63881-L63908
[registry]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L28020-L28089
[static]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L49152-L49200
[file]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h#L738-L750
[unix]: ../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L40908-L40920
