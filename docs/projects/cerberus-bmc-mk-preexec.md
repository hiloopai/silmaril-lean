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

The existing empty-prefix skeleton receipt is compared against the composed
raw order from the derived reader output, the initial/ordinary partition,
`po`, `asw`, and `ctrl`. Its global allocation and initializer store are in
different threads. The test uses a lookup surrogate built from receipt
rows; the receipt does not observe the final map, parent bindings, or raw
`addr`/`data` inputs. Synthetic controls cover map-only and supplied-only
rows, missing and overwritten endpoints, duplicate edges, related threads,
overlapping filters, and dependency membership on resolved IDs.

The next provenance obligation is to prove the queried final bindings
from the pinned leaf/global action-map writes and subsequent `Esseq`
polarity rewrites, and to connect the pinned `do_taint_e` results to the raw
dependency inputs. Neither the receipt surrogate nor this projection
proves those facts, full action-row equality, or installed model parity.
