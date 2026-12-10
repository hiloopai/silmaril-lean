# Reciprocal interference in PLDI 2025 Example 18

`PhaseScheduler.Peer.Reciprocal.main_step` matches each actual selection
of the main thread, preserves the peer's byte and exact sparse borrow tree
on both sides, and carries the peer write permits to the successors.
`match_pool_step` combines this with the peer-selected step from #6322.
It matches either index of the actual two-slot pools and decreases the
total syntax rank whenever the source match is empty.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Reciprocal/Thms.lean)
[Peer-selected proof](pldi25-example18-live-peer.md)

## Exact disjointness

The peer has the existing finite related script of one-byte public
stores and poison lets. Its allocation is distinct from the caller's
pointer-cell allocation, the protected allocation, and every allocation
that the installed callee relation permits a write to. The peer byte
is already public in the initial view. On each side it is allocated
and a one-byte access at its tag must be a fixed point of the borrow
write. All items in the peer tree are unprotected. This last condition
makes that borrow write independent of the current call set.
[Policies and permits](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Reciprocal/Defs.lean)

- The callee matcher records whether the selected match is pure or
  performs a single paired permitted heap overwrite. The source can
  also consume administrative lets. Disjointness of the permitted
  place gives preservation at the peer allocation.
- The checked activation traces read the pointer cell and write the
  protected byte. Transport preserves the peer byte and tree in both
  residual traces. The target free removes the pointer-cell allocation.
  On the source, the two-step pointer load ends at the same state,
  followed by the exact protected store, poison let, and free. The
  proof inverts these steps and keeps both effects away from the peer.
- An unprotected tree has an empty protector-end snapshot at every
  offset. Every visit of that block by the actual `EndCall` fold
  returns the exact input tree, including sparse explicit entries.
  The peer heap byte stays fixed. Filtering the call set preserves
  the peer's write computation because its items have no protectors.
  The final lets are pure.

The theorem starts with the Reserved frame, its site, related installed
programs and arguments, a running related peer on both sides, both peer
permits, and source safety for the physical two-slot pool. The
`Activation.Step` fragment at this entry contains the calls, copies,
dereferences, stores, free, call end, and lets. Allocation, retag, and
`InitCall` are outside this fragment. The separate entry proof starts
earlier and instantiates the original singleton scheduler statement.
[Checked entry handoff](https://github.com/hiloopai/silmaril-lean/pull/6324)

## Mixed schedules and the scheduler API

`reserved_adequacy` proves target safety, matches each observed main
return with the two empty values and the original `PostExit` relation,
and transfers target fair divergence to the source. The finite part
inducts on an arbitrary mixed schedule and uses the matched source
prefix to derive source safety at the next pair.

The peer rank stays fixed on main selections and decreases on peer
selections. In a fair target run, a round with minimum peer rank must
already have a returned peer. Otherwise that round selects the live peer
and decreases the rank. The finite mixed match gives a corresponding
source configuration with its peer returned. At that point, all
remaining steps select slot zero. The proof transports each schedule
round with the same physical state and applies the existing singleton
`LocalSimulation.matchFairDivergence` from #6249 to the current main
phase. It reattaches the returned peer and prepends the actual matched
source prefix. The first round covers active source threads through
either the prefix or the fair suffix's first round.

The mixed finite proof works directly on physical pools. The scheduler
API is instantiated on the projected singleton suffix. A direct
two-slot `LocalSimulation` remains open because `threadRel` has no
physical-state argument. Such an instance would need a representation
whose slot evidence survives either writer's shared-state update, with
a transport proof back to the two-slot physical pools. The checked
results are for one finite no-fork peer script and this model-local
caller. Iris and contextual refinement are outside the result.
[Scheduler interface](pldi25-scheduler-adequacy.md)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)

## Frozen artifact

The archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

Under `coq_artifact/simuliris/theories`, the protected example
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–136`
gives the caller phases. The operational anchors are
`tree_borrows/expr_semantics.v:460–472,481–519`,
`tree_borrows/bor_semantics.v:839–878,918–928,957–977`, and
`tree_borrows/lang.v:364–373`. The scheduling and fair-round anchors
are `simulation/language.v:506–521`, `simulation/fairness.v:202–207`,
and `simulation/adequacy.v:112–155,216–235`.
