# Cerberus BMC: `mk_preexec` action-map projection

At Cerberus pin `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`,
`backend/bmc/bmc_incremental.ml:5418–5460` reads the final `bmc_action_map`
and `parent_tids`. `Preexec.ActionMap.project` models its ID/thread
projection, before memory installation. It resolves the `prod`, `addr`,
`data`, and `ctrl` endpoints through the map (missing keys reject, modeling
unsuccessful `Pmap.find`). It partitions the **supplied** action list by
`initial_tid`, irrespective of whether those rows are reachable in the map.
It filters resolved `prod` independently for same-thread `po` and for
immediate-parent `asw` in either direction. These filters are not assumed
disjoint. It filters the resolved dependency lists by resolved ID-pair
membership in `po`. Order and duplicates are retained; guards are not used.

`project_eq_some_iff` states the exact lists, and `resolve_total` and
`project_congr` delimit the lookup footprint. No unrelated map entries,
global key/ID consistency, freshness, or no-overwrite condition is required
for projection itself. `resolve_roles` instead justifies replacing lookup
with role tags on an explicit footprint: those **final** entries must
exist, name their lookup keys as action IDs, and have the claimed thread.
This can be proved from a write trace or certified scoped lookup facts;
agreement with the supplied action list alone is not sufficient.

## Parameter-free reader composition

`Producer.readerInput` implements the relevant `do_file` assembly
(lines 5500–5524): globals then function actions, and the pinned fold/cons
Cartesian product before internal global and reader orders. Function taint
candidates remain explicit inputs. `Producer.project_reader` derives the
partition and ordered `po` from the global and single-reader roles,
endpoint coverage of the internal orders, final map bindings on those
roles, and presence for dependency endpoint lookups. The reader order
survives whole, and a global-to-reader edge survives only if its global
endpoint is in the reader thread. Initializer origin is not a thread tag.

## From scoped emissions to final roles

In the pin the relevant leaf path is `intermediate_to_bmc_actions`
(`bmc_incremental.ml:4753–4856`), reached by `do_actions_e` and
`do_actions_globs`. It adds each primitive by its own `aid`. `do_create`
emits a store at `initial_tid`; explicit scalar `IStore` and `ILoad`
read the current `tid`. The admitted parameter-free, nonparallel reader
keeps the initial current thread (0, distinct from `initial_tid = -1`).
Ancestor `guard_action` calls change the returned list, not these map
entries. At the end of each `do_actions_e` node the pin writes a separate
UID-to-ID-list entry. In `do_po_e` (`5030–5055`), both kinds of sequence
look up both child lists through the *current* action map after visiting
the children. `Esseq` adds the left rows again with positive polarity,
preserving the enclosed primitive and guard. `Ewseq` adds no rows.

`Writes.install`, `step`, and `run` model those transitions at the
ID/thread/polarity projection. `Pmap.add` is modeled as replacement.
`run_roles` only requires each queried key to hold a row naming that key;
even repeated promotions preserve the full ID/thread view. This is not
an assertion that the polarity is unchanged or that ancestor guards on
the supplied list are installed in the map.

The reader's `MapWrites.first` follows the singleton emissions of the
resolved leaf occurrences in source order. `reads` follows postorder
sequence visits. The cache alignment theorem supplies the actual child
lists independently of the write schedule. `reader_bindings` proves
successful replay, the role of every emitted ID (including inactive
leaves), and preservation of the prior map outside the reader footprint.
The fixed global initializer uses the two `Stage.path` emissions and
its three strong-sequence transitions after UID resolution: store/empty,
empty/store, then allocation/store. `scoped_bindings` composes these
phases in `do_file` order under distinct/disjoint emissions. It derives
both initializer roles and all reader roles, without assuming final-map
agreement. The fixed initializer schedule is factored at the child-list
interface; upstream global UID/cache realization is not proved here.

The unchanged empty-prefix receipt regression now projects the traced
map from the separate leaf-provenance receipt and scoped source, not a
lookup made from skeleton rows. It compares available role fields, raw
order, partition, `po`, `asw`, and `ctrl`. No capture observes the final
map, parent bindings, or raw `addr`/`data` inputs. The synthesized UID
scaffolding and sampled condition are still not evidence of the actual
upstream UID allocator, SSA map, or SAT valuation provenance. Synthetic
controls cover missing reads, last-write replacement, within-reader
collisions, cross-scope overwrite, and role-preserving positive promotion.

Next, connect `do_taint_e`/`do_taint_globs` to the raw dependency candidates
and `parent_tids` to the admitted execution scope. Full action-row
agreement and installed model parity are not claimed.
