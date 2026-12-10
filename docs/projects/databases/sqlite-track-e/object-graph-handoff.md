# SQLite object graph handoff

```lean
import Silmaril.Machine.SQLite.GlobalState.ObjectGraph.All
```

This library import gives Lean readers the selected internal object and pointer
graph, its named main-file read adapter, and the observer's typed opaque handle
projection. The two seams start from the same `ObjectGraph.Snapshot`. The read
seam follows internal storage fields. The public seam uses explicit publication
and compares pointers with public lifetime IDs. [Public import][entrypoint] ·
[Single-import checks][smoke]

## Architecture and source pins

The diagram is the [Architecture of SQLite][arch] figure. Its immutable
`pages/arch.in` artifact is
`702a00612bfe17b8728e1e4cff7dd19a15d605095d78fb1994fd92f3b0b32015`
(Fossil SHA3-256), with SHA-256
`6b5084fd9c58a14b1284b66b8b239bf87057064985370fe8b269d4e34a0158a2`.
The [architecture inventory](architecture.md) records the four groups, eleven
boxes, nine drawn arrows, rendering digests and reproduction commands.

The release comparison uses SQLite **3.54.1** (`SQLITE_VERSION_NUMBER = 3054001`),
Fossil check-in `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`
and mirror commit `57520227c95396ce39ba6ecaac8d475b78dd3964`. The official
amalgamation ZIP SHA-256 is
`0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`.
[Diagram artifact][diagram] · [Mirror manifest][source-id] · [Release archive][archive] ·
[Vendored source and build inventory](../sqlite-track-a/header-inventory/README.md)

| Diagram group and boxes | Selected SQLite 3.54.1 source and Lean seam |
| --- | --- |
| Core · Interface | `sqlite3*`, `sqlite3_stmt*`, `sqlite3_blob*` and `sqlite3_backup*` are the public kinds. `Handle` supplies the resource lifecycle, `PublicHandle` supplies observer-relative publication, and `PointerProjection` checks the corresponding typed pointer observations. [C API][api] · [Close and reaping][close] · [Handle guide](handle-resources.md) |
| Core · SQL Command Processor, Virtual Machine | Prepare produces a Vdbe. The snapshot selects its connection, next statement and B-tree cursor links, along with the connection's statement head and backend slots. The blob's private Vdbe and backup participants also have internal links. The compiler and VM execution contracts have their own [coverage inventory](coverage-v1.md). [Prepare][prepare] · [Vdbe][vdbe] · [Cursor placement][vdbe-cursor] · [Blob][blob] · [Backup][backup] |
| Backend · B-Tree, Pager | A selected Btree reaches `Btree.pBt->pPager` in the nonshared projection. The modeled Pager allocation includes the `PCache`, main file, subjournal and journal slots. The read follows the main file and cache owner, fills a vacant slot from the backing slice on the cold read, and reuses the resident bytes on the warm read. [Btree and BtShared][btree] · [Pager allocation][layout] · [Page acquisition][fetch] · [Backing fill][fill] |
| Backend · OS Interface | `vfsList` gives registry order. The Pager selects its own VFS and reads through the open file's methods. The named read relates the stored path and the descriptor lifetime to the same backing file and checks the supplied I/O and lock grants. [VFS registry][registry] · [Read dispatch][dispatch] · [Unix descriptor and read][unix] |
| SQL Compiler · Tokenizer, Parser, Code Generator | These boxes feed the prepare and bytecode route. The handoff starts from supplied object and file snapshots. The separate Track E front end admits a point `SELECT` fragment. [Tokenizer][tokenize] · [Grammar][grammar] · [SELECT lowering][lowering] · [Compiler scope](coverage-v1.md#compiled-execution-and-file-reads) |
| Accessories · Utilities, Test Code | Track E has separate utility and fixture contracts. The regression fixtures below exercise Lean observations using supplied snapshots. [Utilities][util] · [SQLite test tree][tests] · [Accessories coverage](coverage-v1.md#diagram-groups-and-leaves) |

## Contracts exposed by the import

Names in this table are relative to `Silmaril.Machine.SQLite`. The
[graph guide](object-graph.md), [named storage guide](storage-state.md),
[read seam guide](object-read.md), and [projection guide](public-pointer-projection.md)
give the full field maps and assumptions.

| Lean statement | What it proves |
| --- | --- |
| `GlobalState.ObjectGraph.Snapshot.node_iff`, `node_observations` | A resident node has the exact resource-history entry, indexed typed fields and checked location. The node gives matching flat payload, erased lifecycle state and erased kind observations. [Graph theorems][graph-thms] |
| `GlobalState.ObjectGraph.Snapshot.edge_observations`, `edge_of_field`, `resolves_unique`, `not_resolves_retired_allocation` | A concrete non-null edge gives the flat source payload and target kind. In a represented snapshot, a selected non-null field yields a resolving pointer, and a typed pointer resolves to at most one object. Retiring a backing allocation invalidates its token even when the address is reused. [Graph theorems][graph-thms] |
| `Storage.OpenFiles.resolveRead_spec`, `Storage.readForPager_spec` | Successful resolution binds the named path and descriptor lifetime to one file identity, bytes and granted I/O and lock. The indexed Pager check ties the selected open entry and named-file read access to its main file, VFS, mode, page size and cache owner. [Storage theorems][storage-thms] |
| `Storage.ObjectRead.select_spec`, `read_binding`, `registry_default`, `vfs_eq_registryHead_iff` | Successful pointer selection recovers the Btree and Pager fields, and a successful storage binding uses the selected file, cache and VFS. The default VFS bridge requires agreement of the tagged registry head. In a represented graph, the Pager's VFS and the registry head name the same object exactly when the two observed pointers agree. [Read bridge theorems][read-thms] |
| `Storage.named_cold_warm`, `Storage.clean_hit`, `Storage.ObjectRead.named_cold_warm` | The storage theorem relates the generic row lookup, actual Track B calls, typed Pager returns and VFS observations. The graph bridge identifies the cold exchange and the installed clean bytes with the descriptor-backed page slice. The warm acquisition returns those bytes, and the warm row result equals the cold result with an empty exchange trace. Both preserve the projected file state and the install preserves every other owner/slot pair. An independent clean hit requires agreement with the current backing slice. [Storage theorems][storage-thms] · [Read bridge theorems][read-thms] |
| `PublicHandle.lifetime_preserved`, `retired_no_input`, `zombie_no_input`, `borrowed_close` | Exposure extension keeps an issued identity tied to its original lifetime. Retired bindings and direct zombie DB input fail the active lookup. A borrowed DB binding cannot be translated into a close. [Public ID theorems][public-thms] |
| `PublicHandle.PointerProjection.project_commutes`, `publishedPointer_iff`, `follow_of_payload`, `retired_allocation_no_name` | Given local publication reflection, typed residency and selected field correspondence, a successful `projectIds` gives a successful `projectPointers` whose `toIds` result is exactly the original ID graph. This covers row order, phases, reservation flags, edges and binding slots. The supporting laws characterize typed resolution of published names, derive concrete fields from matching Handle payloads in a represented graph, and rule out a name for a pointer with retired backing provenance. [Projection theorems][projection-thms] |

## Observation boundaries

- **Internal graph.** The caller supplies the indexed payloads, resource history,
  locations, roots and address limit. The model checks extents, bounds and
  alignment. `Snapshot.Represents` includes payload and root agreement,
  disjoint backing and object ranges, and resolution of selected non-null
  fields. Heap tokens are lifetime-specific; static backing stays resident
  for this profile. A tracked start offset is assumed to stay assigned to one
  object during a backing lifetime. An optional present null field and an absent
  slot have distinct observations. C layout extraction, native pointer loads
  and preservation of the snapshot invariants by C transitions are outside
  the profile. [Layout and lifetime assumptions](object-graph.md#storage-and-lifetime-boundary)
- **Named read and cache.** The serial read uses a caller-selected existing
  named main file, typed open entry, fixed OS snapshot, descriptor
  lifetime and grants. The backing identity, open generation, descriptor
  lifetime and object allocation are separate. The caller supplies agreement
  with a parsed image, an admitted full read range, a decoded designated packed
  512-byte rowid leaf and a vacant owned cache slot. The cache observation is
  keyed by owner and slot; residency distinguishes backing, open lifetime,
  page number and size. The read view admits applicable clean residents.
  Dirty and foreign residents stay occupied. The cold install establishes
  agreement for the new resident. Native lock acquisition, path mutation,
  mmap, cache replacement and writeback, interior traversal, balancing, writes,
  rollback, crash recovery and WAL are outside this seam. [Storage boundaries](storage-state.md) ·
  [Read assumptions](object-read.md)
- **Public visibility and authority.** Publication is relative to an observer's
  `Exposure` and tracked slots. An internal root, field link or kind carries
  no publication authority. Unpublished nodes and endpoints are hidden,
  including a private Vdbe reachable from a connection. `Ref` permits typed
  equality and keeps backing provenance, address and offset opaque to the
  consumer. The integration boundary supplies a typed observation through
  `Ref.ofPointer`. Owned and borrowed aliases retain their roles; a null slot
  stays null and a retired slot records a tombstone. A zombie DB can stay
  resident and published with direct input disabled. A child may be
  cleanup-only. Disposal uses the owned binding and the Handle actor and
  lifecycle guards; an admitted final release can reap the zombie. Backup
  destination reservation comes from the full lifecycle history. The
  commuting result assumes the local correspondence at the supplied snapshot.
  Borrowed buffers, caller memory and out-parameter storage, diagnostics,
  allocator pointers, the public VFS surface, callbacks and enumeration
  including `sqlite3_next_stmt` are outside this projection. [Public handle profile](public-handles.md) ·
  [Pointer projection boundary](public-pointer-projection.md)

## Landed revisions and decisive CI

The landed SHA is the revision on main. The exact PR head is the
`headSha` of the linked hosted workflow run. The Lean, required CI and
time-budget jobs verify that head. The final entrypoint's own head and CI
evidence are recorded on its pull request.

| Increment | Landed SHA | Exact PR head | Hosted jobs |
| --- | --- | --- | --- |
| [Named storage #5636](https://github.com/hiloopai/silmaril-lean/pull/5636) | `0eadcd4d2d5d62643c48dba869d17bef14acdd93` | `b41bebbf2297c1fbc8968de6cb90a7160e617149` | [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/46366164193/job/141672417456) · [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/46366164193/job/141673010021) · [Time budget](https://github.com/hiloopai/silmaril-lean/actions/runs/46366164193/job/141673048573) |
| [Internal graph #5640](https://github.com/hiloopai/silmaril-lean/pull/5640) | `8f681da17f451c0aef75424bc50d66675c4179c0` | `af79b385421c345f0087b86e8a158bdefb342b6c` | [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/46366721894/job/141674301538) · [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/46366721894/job/141674932528) · [Time budget](https://github.com/hiloopai/silmaril-lean/actions/runs/46366721894/job/141674964456) |
| [Public IDs #5639](https://github.com/hiloopai/silmaril-lean/pull/5639) | `106ea97a9593e5bb86e18c92b336f1be1f4daa85` | `bcf10492b6629edb2a55b88d6f2f92bc5da1ced8` | [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/46366447961/job/141673210512) · [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/46366447961/job/141674369424) · [Time budget](https://github.com/hiloopai/silmaril-lean/actions/runs/46366447961/job/141674403612) |
| [Graph/storage seam #5658](https://github.com/hiloopai/silmaril-lean/pull/5658) | `9d3fc5b94e5ea0ec73b6c8df9c8bfe74d98438f9` | `4e23a50e5c953408f330c7ace0212d231ab8d4d7` | [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/46367727253/job/141677271125) · [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/46367727253/job/141678220618) · [Time budget](https://github.com/hiloopai/silmaril-lean/actions/runs/46367727253/job/141678255658) |
| [Public pointers #5668](https://github.com/hiloopai/silmaril-lean/pull/5668) | `fb685ee6152a3e6ddb9c01d56d4c74f32bf7c604` | `40312e3d70059bd8e7c7d6ccf84063985acacbaa` | [Lean](https://github.com/hiloopai/silmaril-lean/actions/runs/46368896077/job/141681043014) · [CI](https://github.com/hiloopai/silmaril-lean/actions/runs/46368896077/job/141682014301) · [Time budget](https://github.com/hiloopai/silmaril-lean/actions/runs/46368896077/job/141682053479) |

## Checkout, fixtures and replay

Run in Bash with Git, Elan and the repository's standard check prerequisites.
Lake uses the committed manifest. The pinned toolchain for these checks is
Lean `nightly-2026-11-05` at `67dafde474fbaf278d6d7f822068549bf6e532fa`,
with Mathlib and CSLib at `569134c2fc750d92baa85d50cd925a7e20a93dd2`.
[Toolchain](../../../../lean-toolchain) · [Dependencies](../../../../lake-manifest.json)

For the integrated public import, set `revision` to the full final PR head
listed on the PR. The landed SHAs above can be used to inspect or replay the
corresponding earlier fixture using its linked seam guide.

```bash
set -euo pipefail
revision=FULL_SHA_FROM_PR
git clone --no-checkout https://github.com/hiloopai/silmaril-lean.git
cd silmaril-lean
git fetch origin "$revision"
git checkout --detach "$revision"
test "$(git rev-parse HEAD)" = "$revision"
elan toolchain install "$(cat lean-toolchain)"
(cd corpus/sqlite && sha256sum -c upstream.sha256)
```

The named-read fixture checks rowid 23 on page 2, all 512 bytes of the OS,
exchange and resident slices, the warm result and a different owner's
unchanged slot. It also rejects a mismatched main-file pointer. The pointer
projection fixture checks private Vdbe omission, publication of a zombie
parent and cleanup-only child, aliased bindings, a null slot, inconsistent
field rejection and backing address reuse. The consumer smoke check also
checks that the backing projection of `Ref` is private.
[Read fixture](../../../../Silmaril/Machine/SQLite/Storage/ObjectRead/Checks.lean) ·
[Projection fixture](../../../../Silmaril/Machine/SQLite/PublicHandle/PointerProjection/Checks.lean) · [Smoke check][smoke]

```bash
set -euo pipefail
root=Silmaril.Machine.SQLite
graph=$root.GlobalState.ObjectGraph
checks=(+"$graph".ImportChecks +"$graph".Checks +"$root".Storage.Checks
        +"$root".Storage.ObjectRead.Checks +"$root".PublicHandle.Checks
        +"$root".PublicHandle.PointerProjection.Checks)
lake build --wfail "${checks[@]}"
make check CHECK_TARGETS="${checks[*]}"
lake env lean -DautoImplicit=false -DwarningAsError=true \
  Silmaril/Machine/SQLite/GlobalState/ObjectGraph/ImportChecks.lean
```

The replay driver checks one module's declarations against its imported
oleans in each invocation, so the list includes the implementation proof
modules explicitly. The fixture modules also emit their theorem axiom
audits during elaboration. Compare those dependencies with the permitted
axioms in [policy.toml](../../../../policy.toml). [Replay driver](../../../../tools/compiler-explorer/Replay.lean)

```bash
set -euo pipefail
root=Silmaril.Machine.SQLite
proof=Silmaril.Proofs.Machine.SQLite
graph=$root.GlobalState.ObjectGraph
for module in "$graph" "$graph".{Defs,Thms,All,ImportChecks,Checks} \
    "$root".{Storage,Storage.ObjectRead,PublicHandle,PublicHandle.PointerProjection}.{Defs,Thms,Checks} \
    "$proof".GlobalState.ObjectGraph.Laws "$proof".{Storage,Storage.ObjectRead}.Read \
    "$proof".{PublicHandle,PublicHandle.PointerProjection}.Laws; do
  SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

[entrypoint]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph/All.lean
[smoke]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph/ImportChecks.lean
[graph-thms]: ../../../../Silmaril/Machine/SQLite/GlobalState/ObjectGraph/Thms.lean
[storage-thms]: ../../../../Silmaril/Machine/SQLite/Storage/Thms.lean
[read-thms]: ../../../../Silmaril/Machine/SQLite/Storage/ObjectRead/Thms.lean
[public-thms]: ../../../../Silmaril/Machine/SQLite/PublicHandle/Thms.lean
[projection-thms]: ../../../../Silmaril/Machine/SQLite/PublicHandle/PointerProjection/Thms.lean
[arch]: https://www.sqlite.org/arch.html
[diagram]: https://sqlite.org/docsrc/raw/702a00612bfe17b8728e1e4cff7dd19a15d605095d78fb1994fd92f3b0b32015
[source-id]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/manifest.uuid
[archive]: https://sqlite.org/2026/sqlite-amalgamation-3540100.zip
[api]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/sqlite.h.in
[close]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/main.c#L1269-L1439
[prepare]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/prepare.c#L857-L971
[vdbe]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeInt.h#L458-L536
[vdbe-cursor]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbe.c#L253-L320
[blob]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeblob.c#L20-L36
[backup]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/backup.c
[btree]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/btreeInt.h#L345-L460
[layout]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L4923-L4954
[fetch]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L5614-L5694
[fill]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L3075-L3107
[registry]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L352-L447
[dispatch]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L88-L114
[unix]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os_unix.c#L3463-L3555
[tokenize]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/tokenize.c
[grammar]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/parse.y
[lowering]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/select.c
[util]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/util.c
[tests]: https://github.com/sqlite/sqlite/tree/57520227c95396ce39ba6ecaac8d475b78dd3964/test
