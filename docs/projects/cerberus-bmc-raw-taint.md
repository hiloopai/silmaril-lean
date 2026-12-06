# Cerberus BMC: raw taint candidates for the scalar reader

At the Cerberus pin `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`,
`backend/bmc/bmc_incremental.ml:5080–5416` is the taint pass. It precedes
the reader's `do_po_e`; globals initialize their named taint to empty,
and `do_file` uses the function's returned dependencies. This is not
the dependency filter at `mk_preexec`, and it does not use a guard
valuation. The existing `CoreDirectData`/`CoreVariadic` source fragment
covers direct data flows and clean conditions, while `Branch.Body.ctrl`
constructs the known branch edges from four sites. Neither traverses
this reader's tainted comparison, patterns, and both effect arms.

`TypedBranch.Taint.walk` traverses the actual expanded typed scalar syntax
in the admitted slice, with scoped effects, singleton emissions, and
pre-order action-map access. A load returns its singleton ID taint;
sequence and case binders write the whole set (including each leaf of
a tuple or constructor pattern). An unbound symbol fails, not defaults
to empty. Pure operands, cases, operations and both pure-if arms thread
the taint map in traversal order. Pure calls and implementation constants
follow a supplied occurrence expansion. `walk_load_bind` and `truth_atom`
identify the load-to-binder and negated comparison transfer. `walk_store`
constructs raw address and data candidates from the pointer and RHS
taint sets, without assuming that those sets are empty.

`ids_of_visit` and `if_cache` join taint lookups to actual unmasked
child inventories in the independently derived cache. They use local
key-to-action-ID facts: `MapWrites.first_binding` provides these for
emitted reader IDs before promotion. `walk_if` places the Cartesian
product of the condition's taint atoms and the two concatenated arm
lists before the arms' internal control candidates. `Ecase` does the
analogous operation after binding all its patterns and visiting all its
cases. The pin's Lem `Pset.elements` enumerates in comparator order:
the model normalizes taint unions to ascending distinct IDs. Dependency
list union instead concatenates, and the pin's nested fold/cons product
reverses the traversal order without removing duplicates (a singleton
source with yes/no arms emits no-edge then yes-edge).

The unchanged empty-prefix regression executes this walk on the checked
source. It compares raw `ctrl` and feeds **all derived candidates** into
`mk_preexec` projection using the traced final map, then compares the
projected `ctrl`. Its address and data candidates evaluate to empty;
synthetic nonempty global taint produces both kinds, including the coarse
tuple binder's effect on the RHS. Other synthetic controls change
converter taint, vary guard activity, and check set versus list ordering.
The regression supplies a taint-only expansion representative for the
checked integer converters, not a capture of their translated pure map.

The exact combinator theorems do not yet prove the complete reader
comparison scaffold for every admitted input against the actual upstream
pure-inline map. That needs a scoped post-translation correspondence for
both converter calls (including the return wrapper), and their taint-map
updates, not simply the sampled expansion representative. The receipt
contains no raw `addr`/`data` observations. Actual upstream UID/SSA and
translated-condition provenance and `parent_tids`/no-parallel realization
remain separate. This is not a general taint or installed parity result.
