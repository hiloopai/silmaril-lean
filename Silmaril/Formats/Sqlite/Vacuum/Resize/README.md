# In-place clustered VACUUM with a page-size change

[Resize.replay](Defs.lean) checks a **512 → 1024** resize and
NONE → INCREMENTAL together. Use the [singleton declaration](../Clustered/README.md),
catalog key 1, roots 2 → 3, zero reserve, `{ pageSize? := some 1024 }`
and no INTO. Both images must pass independent `Clustered.verify`
calls with the same reader limits. No other size pair, catalog rewrite
or secondary index is enabled here.

## What the bytes and request establish

The caller supplies immutable closed images, actual INTO intent and the
effective request on an ordinary on-disk rollback connection. The source
is the **post-PRAGMA** image immediately before VACUUM. The header
reveals the actual size and mode. It cannot authenticate a pending
connection request, journal mode DELETE, absence of sidecars or locks.

- `checkRequest` distinguishes the actual source profile from the explicit
  requested size. It rejects reserve overrides and requires `Options.geometry`
  on the original header to resolve to (1024,0).
- [TransitionAt](../InPlace/Defs.lean) takes the resolved size. All other
  obligations are shared with `InPlace.Transition`, which still supplies
  the actual source size. They include ordered catalog and tree observations,
  encoding, cache size, user version, application ID, equal reserve,
  cookie and counter increments modulo 2³², matching version-valid-for
  and zero output freelist. `Replay.changed` proves that every accepted
  resize fails the same-size relation.
- [prepare](Prepare.lean) uses the shared mode header with the new page
  size. `Request.allocation` proves that its sole largest root agrees with
  the allocator in the new geometry. This shortcut depends on the single
  root. [framePlan](../Rebuild.lean) lays out cells and catalog anew using
  target usable size, page addresses and header framing.
  [populateMaps](../WholePlan/Maps.lean) reparses the provisional bytes and
  uses their forward links. The candidate carries these construction
  equations, the counter advance and successful replay of the final bytes.
- [Theorems](Thms.lean) use the two parsed headers. Each file length is its
  own page count times page size. The pending-byte page has no ownership
  claim. Both snapshots provide exact ownership, independently bound
  catalog roots, empty unlimited clustered full reports and ordered unique
  primary keys. The target has largest root 3, root parent zero and map
  agreement with the recovered immediate parents. Replay checks exact
  ordered entry bytes and declared rows. Slot coverage includes all
  interior and leaf records despite different heights.

The lock page changes from 2097153 to 1048577. NONE has no maps. At
1024 usable bytes, the new stride is 205. Maps begin at 2 and 207.
`Request.pending` proves the nominal map at 1048577 moves to 1048578
and ordinary allocation skips both. This is arithmetic in the model.
The file experiment below reaches only the first map.

## Pinned reference

In [SQLite 3.54.1](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
the page-size and auto-vacuum PRAGMAs store pending settings while
queries read the current B-tree (145914–145929, 146115–146161).
Page-size validation and the greater of existing and requested reserve
are at 75830–75904. VACUUM sets the temporary database's initial and
requested size, clears the in-place size request for WAL, sets the
mode, copies metadata and rebuilds main (162405–162566).
The backup uses separate page sizes and a byte-based truncation calculation
(84849–84945, 85135–85178). Pending-byte and map numbering are at 72295
and 73790–73802. The pure builder models final images only.

The [regression](../../../../../tests/formats/sqlite-vacuum/clustered.py)
pins the source, stock and Lean SHA-256 digests. Lean prepares before
stock runs. On a copy in DELETE mode, set auto_vacuum to INCREMENTAL
then page_size to 1024, capture main and run VACUUM main on the same
connection. Before VACUUM, queries still returned 512 and NONE and the
captured bytes equaled the original. This observation is fixture-specific.

| Image | Page size | Pages | Free | Levels | Interior records | Cookie / counter |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Source | 512 | 33 | 4 | 3 | 24 | 3 / 5 |
| Stock and Lean | 1024 | 15 | 0 | 2 | 11 | 4 / 6 |

All 480 records, typed SELECTs, catalog identity and quick/full results
agree. Output bytes differ. SQLite ignored size 1000 here, producing the
same file as an absent request. The opt-in rule refuses both, explicit
512, legal 2048, a 1024 source, FULL output, reserve override and INTO.
It rejects a wrong child parent. A stale counter, one changed interior
value and an appended half-page passed both stock checks but failed replay.

## Reproduce

Base `cae45ab73b879e5bef3586148b07efecd8fe8df7`.
The regression builds and checks the bundled shell's source ID.

```sh
lake build --wfail Silmaril.Formats.Sqlite.Vacuum.Resize.Thms Silmaril.Formats.Sqlite.Vacuum.Thms sqlite_vacuum_lean
bash tests/formats/sqlite-vacuum/run.sh
```

The contract relies on the shared reader and projection accurately
representing the file. It gives no writer totality, general SQL/PRAGMA
parity, journal execution, pager equivalence or publication guarantee.
