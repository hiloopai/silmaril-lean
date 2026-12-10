# SQLite object graph and named-file reads

Import `Silmaril.Machine.SQLite.Storage.ObjectRead.Thms` for the selected
internal read path. The bridge uses the [object graph](object-graph.md)
and the [storage adapter](storage-state.md). The public handle lifecycle
has its own [contract](handle-resources.md).

| Input | What the bridge checks |
| --- | --- |
| Selected typed Btree ID and observed pointers | `ObjectRead.select` checks that the Btree is resident at its observed pointer. It follows `Field.btreePager`, `Field.pagerMainFile`, `Field.pagerCache` and `Field.pagerVfs`, then checks that the targets resolve at the supplied pointers. `select_spec` recovers the indexed Btree and Pager payloads. |
| Observed `vfsList` head | The graph head resolves at the supplied root pointer. `registry_default` connects it to `Storage.defaultVfs` given agreement of the tagged head observation. The Pager can select a different VFS. Under `Snapshot.Represents`, `vfs_eq_registryHead_iff` identifies the two VFS objects exactly when their pointers agree. |
| Open-file, OS and grant snapshots | `readForPager` checks the selected Pager against the open entry, including its VFS, opened path and mode. `read_binding` identifies the adapter's file, cache and VFS with the graph targets. `OpenFiles.resolveRead_spec` supplies the path and descriptor mappings to the same OS file identity, the backing bytes and the supplied I/O and lock grants. Allocation provenance, typed object IDs, descriptor lifetimes, file identities and open generations are distinct. |
| Designated leaf and vacant slot | The caller supplies the parsed backing image, page view, admitted I/O range, leaf decoding and a vacant slot owned by the selected cache. The image page size must agree with the checked Pager. The slot and its contents come from `Storage.CacheState`, independently of the `PCache` pointer. |

`ObjectRead.named_cold_warm` uses the storage theorem to identify one
complete cold exchange with the descriptor-backed page slice and the
bytes installed in the selected clean resident. It invokes `clean_hit`
for the warm acquisition and identifies its bytes with that same slice.
The subsequent warm B-tree result equals the cold result and has an
empty exchange trace. Both outcomes preserve the projected `FileState`.
`readView_installClean` identifies the projected cache change, and every
other cache owner/slot pair retains its original observation.

The graph, registry, open-file table, OS snapshot and grants are fixed
inputs. The only state change expressed by the bridge is the installation
in `Storage.CacheState`. Native pointer loads, the contents of the concrete
`PCache` struct after fill, descriptor-number acquisition, lock transitions,
eviction, writes and WAL are outside this theorem. The fixture supplies
only the selected local graph observations and leaves the rest of the
graph unconstrained.

## Source

The source is SQLite 3.54.1 at mirror commit
`57520227c95396ce39ba6ecaac8d475b78dd3964`. See the
[release and archive pin](object-structs.md#source-pin) for the Fossil
check-in and amalgamation checksum.

- `Btree.pBt->pPager` supplies the Pager; the `sqlite3PagerOpen` allocation contains the Pager, `PCache` and main file storage. [Btree and BtShared][btree] · [Pager layout][layout]
- `vfsList` supplies the default VFS. `sqlite3OsRead` dispatches through the open file; the Unix implementation uses the file's descriptor on the ordinary read path. [Registry][registry] · [Read dispatch][dispatch] · [Unix read][unix]
- Pager fetches from `PCache` and reads the database page on a miss. [Pager fetch][fetch] · [Backing read][backing]

## Checks and kernel replay

```bash
set -euo pipefail
root=Silmaril.Machine.SQLite.Storage.ObjectRead
lake build --wfail +"$root".Checks
make check CHECK_TARGETS=+"$root".Checks
for module in "$root".{Defs,Thms,Checks} Silmaril.Proofs.Machine.SQLite.Storage.ObjectRead.Read; do
  SILMARIL_REPLAY_MODULE="$module" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

The fixture checks two distinct VFS descriptors, a named database and a
vacant slot. It reads rowid 23 on page 2, compares the full 512-byte OS,
cold-exchange and resident slices, checks the warm acquisition and row
result, and checks that another owner's slot stays vacant. An incorrect
main-file address is rejected even with matching allocation provenance.
The check module prints the public theorem axioms for comparison with
[the repository policy](../../../../policy.toml).

[btree]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/btreeInt.h#L345-L460
[layout]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L4923-L4954
[registry]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L352-L447
[dispatch]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L88-L114
[unix]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os_unix.c#L3463-L3555
[fetch]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L5614-L5694
[backing]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L3075-L3107
