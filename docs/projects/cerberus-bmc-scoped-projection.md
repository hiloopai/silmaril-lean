# Cerberus BMC: scoped thread state and projection

This is the parameter-free, single writable-global signed-`int` reader
and its admitted strong-sequence store prefixes. The signed parameter
lane is separate.

## Pin audit

At `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, `backend/bmc/bmc.ml:239–252`
constructs a fresh `BmcConcActions` state and runs that module's `do_file`
on it. `backend/bmc/bmc_incremental.ml:4405–4407` initializes current
`tid = 0`, next `tid_supply = 1`, and `parent_tids = Pmap.empty`.
`get_fresh_tid`, `put_tid`, and `add_parent_tid` (`4477–4512`) change these
fields only through their calls at `4931–4937`. The `Epar` clause saves the
enclosing thread, allocates and installs a child thread, records the
child-to-parent binding, and visits the child, for each branch; then it
restores the enclosing thread. Restoration does not undo the parent
entries or reclaim thread IDs.

In this `do_file` (`5500–5524`), global actions come first, then global
order and empty global taint seeding. The parameter action list is empty
for the admitted reader. Next come reader actions, reader taint, reader
order, and `mk_preexec`. Neither order nor taint writes those thread
fields. The initializer's allocation row is tagged `initial_tid = -1`
(`bmc_conc.ml:36`, `bmc_incremental.ml:4707`), not a change to the current
thread. The explicit initializer store and reader actions use the current
thread, which the scoped proof establishes is still zero. The initializer
footprint is checked independently of a final action-map observation.

## Closure and composition

`ParentScope.spawns` follows the effect children of the admitted action
pass, including both `Eif` arms, every list child, and the virtual children
of *both* `Esave` and `Erun`. Missing expansions and exhausted fuel fail;
a visited `Epar` records its occurrence even when its child list is empty.
`no_spawns` derives an empty footprint from a successful `Order.resolve`
at the same fuel, path and expansion scope. `initializer_no_spawns`
checks the scalar initializer's effect body. Thus `check_of_resolve`
closes the thread-state projection of the pinned execution: no parent
writes, no fresh thread consumption, no changes to the current thread.
This is not inferred from the receipt's `asw` field.

`Producer.Scoped.build` registers the source effect expansions, computes
the guarded actions and the independent postorder UID cache, and resolves
and replays order against that cache. It checks distinct reader emissions
and disjointness from the two initializer emissions. Reader raw taint is
computed on the pre-reader-order map, seeded by the clean global, before
reader order promotions. The final projection resolves raw order and
dependencies with roles from the post-order map. Its ordered input is the
initializer-to-reader product, the initializer's allocation-to-store
edge, then the reader's derived order. The returned proof fields expose
thread closure, order replay, reader inventory agreement, the projection
call and empty `asw`. The raw and projected dependencies and intermediate
maps are separately available.

Remaining inputs are the accepted spine, fuel, occurrence UID and leaf
emission supplies (including the two global leaves), the effect-inline
depth admission, condition values, and pure-occurrence expansions. The
incoming action cache is not used. Successful computation does not prove
that these supplies match installed upstream UID/SSA allocation, prepared
library lookups, translated conditions or a SAT model. Nor does it prove
completeness outside this scope.

The unchanged receipt regression compares derived raw order, partition,
projected order, `asw`, and projected control. It also compares raw taint
with the standalone walk, not with unsupported raw `addr`/`data` receipt
observations. A synthetic control puts `Epar` inside the virtual `Erun`
child: it is found at the virtual child path, and both thread closure and
order resolution reject it.
