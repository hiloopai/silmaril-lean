# Disjoint live-peer steps in PLDI 2025 Example 18

`PhaseScheduler.Peer.match_step` matches every actual step of a related
peer script with exactly one source step. The caller retains its
`PhaseScheduler.Phase` in the new shared state. `match_pool_step`
gives the same result at index one of the original two-slot
`Activation.Step` pools. Slot zero's two expressions stay fixed and the
sum of the two target ranks decreases. `match_pool_steps` transports any
finite stretch of consecutive peer selections. A running peer is
reducible, and a peer return is the empty value on both sides.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Thms.lean)

## Peer program and interference

The peer runs a finite sequence of literal one-scalar stores. It discards the
poison from each write before taking the next command and returns the empty
value. Corresponding writes use the same place and related scalars. The
place is allocated on both sides, public in the original frame, and in
an allocation distinct from both the caller's pointer cell and the
protected byte. Each side's borrow write must be a fixed point on the
selected tree under its current call set. A store can change the heap
value at the peer byte. The proof inverts the combined operational leaf,
including its overlapping zero-store rule, and constructs the concrete
source successor. Both heaps retain every other byte and both sides
retain their block trees and call sets.
[Peer syntax and permits](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Defs.lean)

The Reserved proof transports the allocation and frame through the paired
overwrite. The Active and cleanup cases retain the protected scalar,
pointer cell, and target zero. Publication and call exit retain the
public byte, the ownership map at that phase, and the operational call
evidence. The peer byte stays public after activation, publication, and
logical token erasure.

For unfinished activation, the original proof now records the copy and
write sites in both residual traces. The old `Activation.activate_after_f`
theorem embeds these traces in the original operational leaf. Disjointness
makes the read of the entire local copy range independent of the peer
overwrite, and the two writes commute at distinct locations. Pure steps
retain the overwrite too. The trace transport also preserves the peer's
byte, tree, and call-set-dependent permit across activation. The change
to the `Phase.activating` constructor records these actual trace
witnesses. The singleton scheduler theorem still has its original statement.
[Activation trace API](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Activation/Trace/Thms.lean)
[Singleton proof](pldi25-example18-phase-scheduler.md)

## Remaining scheduler obligations

The result supplies the peer-selected case in shared physical state for
each of the main phases. The fixed-pool interface in #6249 requires
`threadRel` evidence that is independent of shared state and a
`stateRel` restored by either selection. The two-slot instantiation
still needs a representation that keeps the main phase and the peer
permission available to those two fields, with exact transport to the
physical two-slot pools. The reciprocal interference proof must account
for admitted callee writes, the local free, and the `EndCall` borrow
update and call-set removal. Disjoint callee effects and the stability
of the peer access under call removal are the corresponding local
obligations. The result covers the peer's progress, rank, and return
under peer selections. Full mixed-schedule safety, main return
matching and fair-divergence transfer remain at that interface.
The model is fixed-pool and no-fork. Entry allocation and retag, the
Iris interpretation, and contextual refinement are separate.
[Scheduler interface and adequacy](pldi25-scheduler-adequacy.md)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)

## Frozen artifact

The [PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, the protected example
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–136`
gives the caller's phases. The peer is an additional model-local script
using the checked rules in `tree_borrows/expr_semantics.v:460–464,489–504`,
`tree_borrows/bor_semantics.v:890–904,918–926`, and
`tree_borrows/lang.v:364–373`. The no-fork primitive and scheduling
instances use `simulation/language.v:257–263,506–521` and the closed
state and step obligations in `simulation/closed_sim.v:35–54`.
