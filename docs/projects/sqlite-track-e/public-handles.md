# SQLite public handles

`Silmaril.Machine.SQLite.PublicHandle.Thms` models an observer's explicitly
published SQLite handles. The closed kind index covers `sqlite3*`,
`sqlite3_stmt*`, `sqlite3_blob*` and `sqlite3_backup*`. An opaque
`PublicId kind` identifies a lifetime within an exposure history. An owned
or borrowed binding can carry that identity to a tracked slot. Two slots can
alias one lifetime while carrying different roles. The Lean model checks the
role of the supplied binding before disposal. The C ABI carries no role tag.

The source is SQLite **3.54.1**, Fossil check-in
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`,
mirror commit `57520227c95396ce39ba6ecaac8d475b78dd3964`.
The amalgamation and exact source pin are in the Track E inventory.
[Source pin](object-structs.md#source-pin) · [Pinned API](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/sqlite.h.in)

## Publication and lifecycle

`Step` translates a typed call to the landed `Handle.Step`, then interprets
its reply at the public boundary. Ready and close-only open results and the
non-null creation replies publish owned handles. A null result publishes no
identity. The exposure history appends names and preserves all earlier
name-to-lifetime lookups. Retained bindings consult the current history on
each input. A tombstone denies input and gives a retired slot observation.
The publication helper interprets a reply supplied by the integration
boundary; a modeled call must also satisfy the translation and
`Handle.Step` premises. [Landed lifecycle contract](handle-resources.md)

The ID projection walks the publication history, so an unexposed object can
have a supported internal kind and still be absent from the public graph.
The graph's edges point from a statement or blob to its connection and
from a backup to its source and destination connections. An endpoint
appears when its lifetime was published. Edges describe participants.
Binding and lifecycle checks govern use and disposal.

A busy deferred close preserves the DB's identity and marks it as a zombie,
with direct DB calls disallowed. The admitted release of an existing
dependent can reap the zombie and retire all aliases. Backup destination
reservation is computed from the full lifecycle history and remains
separate from the DB phase. The selected `sqlite3_db_handle` query returns
an existing name through a borrowed binding when the statement and its
ready parent pass the profile guards. It also admits a null input.
[Close contract](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/main.c#L1269-L1439) · [DB alias implementation](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeapi.c)

## Profile limits

- Blob open and backup init cover successful creation. The lifecycle
  profile uses distinct source and destination DBs and preserves the
  destination through finish. It does not model statement execution,
  blob reopen, backup step or diagnostic access on a failed open.
- The graph excludes borrowed buffer and caller-memory pointers, including
  column text/BLOB, diagnostic strings, the prepare tail and storage for
  out-parameters. It observes the typed handle result of an out-parameter.
- Allocator pointers, allocator-backed data results and the public VFS
  surface are separate. The existing allocator and default VFS borrow
  contracts remain available.
- Callback arguments and `sqlite3_next_stmt` are outside the publication
  profile. The latter walks the Vdbe list, which can include a blob's
  private Vdbe. Admitting enumeration would require modeling the pointers
  that it actually publishes.

[GlobalState boundaries](global-object-state.md) · [Blob and backup profile](handle-resources.md#blob-and-backup-participants) · [Pinned Vdbe API](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/vdbeapi.c)

## Checks

```sh
lake build --wfail +Silmaril.Machine.SQLite.PublicHandle.Checks
make check CHECK_TARGETS=+Silmaril.Machine.SQLite.PublicHandle.Checks
```
