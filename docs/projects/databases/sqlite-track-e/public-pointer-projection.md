# SQLite public pointer projection

Import `Silmaril.Machine.SQLite.PublicHandle.PointerProjection.Thms` for
`projectPointers`, `toIds` and `project_commutes`. The projection uses SQLite
3.54.1's four opaque handle kinds in this profile. Each `Ref HeapId kind`
supports typed equality and retains full pointer identity internally. The
address, offset and allocation token are private fields. The integration
boundary can submit a typed pointer through `Ref.ofPointer`.
[Definitions][defs] · [Theorems][thms] · [Public handle profile](public-handles.md)
· [Pinned SQLite source](object-structs.md#source-pin)

```text
  Snapshot + Exposure + Roots ── projectPointers ──► Graph Ref
               │                                        │
               │ read the Handle history                │ toIds with NameLookup
               ▼                                        ▼
  History  + Exposure + Roots ── projectIds ────────► Graph PublicId
```

The two routes use one observer's explicit `Exposure` and binding slots.
`Snapshot.roots.handles`, `Snapshot.roots.vfs` and the kind of an internal node
supply no publication evidence. `projectPointers` reads Handle history for
lifecycle phases and backup destination reservation. It resolves public names
to resident typed pointers and checks each visible statement or blob connection
and each visible backup participant against `Snapshot.follow`. Unpublished
endpoints are erased. A visible field or pointer with inconsistent backing
makes the pointer projection fail. [Internal object graph](object-graph.md)

`Corresponds` states the local obligations used by `project_commutes`.

- **Publication.** The supplied observer's `NameLookup` returns a name exactly
  when that name has a published key of the same kind whose pointer resolves
  in the snapshot. `publishedPointer_iff` identifies the typed key and raw
  resolution used by this check.
- **Residency.** A published key with a matching present history entry has a
  correctly tagged `LocalId` and a resident pointer. The premise includes
  zombie backing storage.
- **Fields.** Each emitted connection edge agrees with the concrete selected
  field and the published endpoint's resolved pointer. In a represented
  internal snapshot, `follow_of_payload` obtains the concrete field equality
  from the exact history entry, its typed payload and both resolutions.

Given these premises and a successful `projectIds`, the theorem constructs a
successful pointer graph and proves that `toIds` returns exactly the same
ID graph, including row order, phases, reservation flags, edge endpoints,
slots and binding roles. `Snapshot.Represents` and
`Snapshot.node_observations` still describe the full internal object-to-ID
representation. `toIds` acts on an already public graph and loses pointer
placement and provenance.

## Lifetimes and authority

Owned and borrowed slots can observe one pointer. Their roles remain
distinct, and a null slot stays null. A zombie DB remains resident and
visible and direct DB admission is disabled. An existing child may be
cleanup-only according to Handle history. An observed pointer or opaque ID
grants no lifecycle authority.
API admission and disposal use the binding and Handle guards from the
public-handle layer. Retired slots retain a tombstone observation and their
nodes disappear. An old allocation token cannot resolve after reuse of its
numeric address. [Handle lifecycle](handle-resources.md)

The slice excludes borrowed buffers and caller memory, including column
text and BLOB data, diagnostic strings, prepare tails and storage for
out-parameters. Allocator pointers and public VFS handles have separate
contracts. Callbacks and enumeration such as `sqlite3_next_stmt` are outside
the publication profile. Enumeration can reach a private Vdbe and would
need its own publication semantics. Native extraction of a snapshot and
preservation of the correspondence across C execution are outside this
snapshot result. [Internal layout and reuse boundary](object-graph.md#storage-and-lifetime-boundary)

## Checks

The fixtures exercise a private Vdbe reachable by both an internal root and
a connection field. Both public routes retain the same published statement
and its zombie parent, including owned and borrowed aliases and a null slot.
Separate checks reject a mismatched concrete connection field and observe a
fresh allocation at a retired public pointer's address.

```sh
root=Silmaril.Machine.SQLite.PublicHandle.PointerProjection
lake build --wfail +"$root".Checks
make check CHECK_TARGETS=+"$root".Checks
for module in "$root".{Defs,Thms,Checks} \
    Silmaril.Proofs.Machine.SQLite.PublicHandle.PointerProjection.Laws; do
  SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

[defs]: ../../../../Silmaril/Machine/SQLite/PublicHandle/PointerProjection/Defs.lean
[thms]: ../../../../Silmaril/Machine/SQLite/PublicHandle/PointerProjection/Thms.lean
