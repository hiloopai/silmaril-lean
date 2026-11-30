# SQLite storage state for named reads

Import `Silmaril.Machine.SQLite.Storage.Thms` directly or through
`Silmaril.Machine.SQLite.Backend.All`. The adapters cover serial reads of
the existing named main database, including the admitted cold and warm
reads of a caller-designated packed 512-byte rowid leaf. They use the
[global object state](global-object-state.md) for typed SQLite identities
and the [Track E backend](architecture.md) for executable observations.

## State and connectors

| Observation | Connector |
| --- | --- |
| Ordered VFS registrations | The landed `GlobalState.VfsRoots` holds registrations. `defaultVfs_eq_some` checks the default projection to `LocalId .vfs` against the original tagged registration. |
| Open SQLite file object | `OpenFiles` keys `OpenFile` by `LocalId .file`. An entry carries the selected VFS, its stored path and backing-local handle generation, its actual open mode, and an OS descriptor lifetime. |
| OS snapshot | `OsState` maps paths and descriptor lifetimes separately to `FileId`, then maps each file identity to its bytes. Two names and two descriptors can share one backing. A changed path can resolve differently while the descriptor still addresses the original bytes. |
| I/O and locking assumptions | `OpenFiles.resolveRead_spec` exposes both links to the backing, the bytes, and the supplied I/O grant and shared or exclusive lock grant for that descriptor and file. Both modes admit reads once granted. |
| Indexed Pager | `readForPager_spec` follows `LocalId .pager` to its main file and `LocalId .pageCache`, checks the VFS, path and mode against the open entry, and supplies `Pager.ReadAccess` through the existing `NamedMainFile.readAccess`. |
| Cache | `CacheState` keys a slot by its `LocalId .pageCache` owner and `BufferedPageSlot`. Residency carries an open-file ID, the backing file ID, the page number, size and handle generation, bytes, and a clean or dirty tag. |

`ReadBinding.namedFiles` is the selected backing's one-path projection into
`VFS.FileMap`. `ReadBinding.live` proves the existing `VFS.Opened.Live`
observation of this projection. The resolver checks agreement of the
stored opened path and descriptor in the supplied snapshot. Registry
membership and the selected VFS stored by an open are independent.

`CacheState.readView` selects one owner and the clean residents of the
selected backing and open lifetime. Dirty and foreign residents are
unavailable to the existing read adapter and stay occupied in the source
cache. `CleanAgreement` is a separate premise about a complete admitted slice in the
current backing snapshot. A clean tag alone carries no freshness proof.
`clean_hit` uses that premise to identify the bytes of the actual cache
hit with the backing slice, with an empty VFS trace.

`named_cold_warm` applies the existing Track B leaf theorem to the
projected file and cache. It identifies the generic B-tree run on the
decoded bytes, both actual Track B calls, the handled two-call Pager
return, and the two VFS observations. The cold trace contains one
complete read and the warm trace is empty. The cold exchange establishes
agreement with the OS backing for the exact bytes installed in the
selected slot. `CacheState.readView_installClean` identifies that
installation with the existing `PageRead.Cache.install`.
`CacheState.installClean_other` preserves every other owner and slot.

The OS snapshot and grants are abstract inputs. Native descriptor
lifetimes, lock acquisition and contention, path normalization and
mutation, cache eviction and writeback, and crash behavior are outside
this profile. The later internal graph can connect these typed lookups to
its lifetime and reachability premises.

## Source pins

The reference is SQLite **3.54.1**, Fossil check-in
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`,
mirror commit `57520227c95396ce39ba6ecaac8d475b78dd3964`. The official
`sqlite-amalgamation-3540100.zip` has SHA-256
`0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`.
[Release and archive pin](object-structs.md#source-pin)

- The VFS registry and the dispatch through `sqlite3_file` motivate the
  separate registry, open-file, and permission observations. [Registry][registry] · [Open dispatch][vfs-open] · [Read and lock dispatch][vfs-io]
- The Unix implementation carries both a descriptor and an inode reference
  in `unixFile`. The inode lookup takes its device and inode key from the
  open descriptor. [Open-file fields][unix-file] · [Inode key][unix-key] · [Descriptor lookup][unix-identity]
- Pager acquires by page number and calls `readDbPage` to fill from backing.
  PCache owns the dirty list and changes the dirty flag independently of slot
  lookup. [Pager acquisition][pager-fetch] · [Page read][pager-read] · [PCache fields][cache] · [Dirty and clean][cache-status]

## Checks

```sh
root=Silmaril.Machine.SQLite.Storage
lake build --wfail +"$root".Checks +Silmaril.Machine.SQLite.Architecture.All \
  +Silmaril.Machine.SQLite.GlobalState.AggregateChecks +Silmaril.Machine.SQLite.BTree.Checks
make check CHECK_TARGETS=+"$root".Checks
```

The fixtures exercise aliasing, mode mismatch, missing grants, owner and
open-lifetime isolation, dirty residents, a cold/warm row hit, and a
short read that leaves the target vacant. They print the adapter theorem
dependencies for comparison with the [axiom policy](../../../policy.toml).

[registry]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L352-L447
[vfs-open]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L215-L233
[vfs-io]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os.c#L88-L114
[unix-file]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os_unix.c#L256-L278
[unix-key]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os_unix.c#L1282-L1288
[unix-identity]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/os_unix.c#L1527-L1584
[pager-fetch]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L5614-L5694
[pager-read]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pager.c#L3075-L3107
[cache]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pcache.c#L41-L54
[cache-status]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/pcache.c#L593-L626
