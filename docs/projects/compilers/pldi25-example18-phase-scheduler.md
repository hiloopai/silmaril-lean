# Ranked scheduler simulation for PLDI 2025 Example 18

`PhaseScheduler.phase_step` matches every concrete target step from a
related phase with a finite source run and restores the phase relation.
`PhaseScheduler.scheduler_adequacy` starts at the Reserved call to `f` in
the original `Activation.Step` singleton pools. Given source pool safety,
it proves target pool safety, matches each observed target return, and
transfers target fair divergence to the source. At return both values are
empty, the written byte is public, the logical call token is erased from
the `StateRel` index, and the runtime call is absent on both sides.
[Phase step and local simulation](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Simulation/Thms.lean)
[Scheduler theorem](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Thms.lean)

## Premises and phase changes

The initial `Callee.World` supplies the Reserved ownership and well-formedness
evidence, the private heaplets, the runtime protector, and a fixed-point
write permit on each side for each allowed public place. The activation
`Site` supplies the one-byte local cell, its separation from the protected
location, and the required allocation and borrow trees. The installed tables
must satisfy the source-indexed `Callee.ProgramRel` for related arguments.
It admits straight-line bodies with related results, permitted scalar
writes, and administrative lets. Permitted public writes use allocations
distinct from the activated byte's allocation. The observation relation
must relate the two integer zeros.
[Phase and premise definitions](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Defs.lean)
[Ranked callee proof](pldi25-example18-ranked-callees.md)

- During `f`, the callee step preserves the Reserved frame and the
  activation site. On resumption, the literal four-step activation proof
  constructs both remaining traces and their Active endpoint from that
  preserved state. Inversion of the actual target copy, dereference,
  zero store and result let identifies each successor with the computed
  trace. The source writes 10 at activation. The final let reaches the
  Active call to `g`, with the runtime protector and the disjoint write
  permits.
- During `g`, the callee step preserves Active ownership, the source
  cleanup premises and the target zero. Once `g` resumes, the actual
  target free matches five source steps through the post-`g` copy,
  dereference, zero store, result let and free. The checked suffix gives
  the published byte and the owned empty logical payload at this boundary.
  The runtime protector remains present until `EndCall`.
- Each subsequent target step has a matching source step. The post-free
  let reaches `EndCall`, the checked exit erases the logical token and
  removes the runtime call, and the final let produces the empty results.

[Literal activation](pldi25-example18-open-call.md)
[Post-`g` load](pldi25-example18-after-g.md)
[Call exit](pldi25-example18-endcall.md)

## Rank and scheduler scope

The scheduler rank is the callee rank applied to the actual target
expression, including its continuation. The only zero-source-step cases
come from the callee step, which strictly decreases this measure by
removing a target administrative let. The same rank is used after
packing and unpacking the selected slot. Activation and cleanup each
make positive source progress at every target step.

The pool contains exactly one slot at index zero. The scheduler
presentation carries the physical state in that slot and uses `Unit` as
the separate shared state. The proofs transport the original reductions
and finite schedules in both directions, preserving safety, active
indices, and fair runs. Inversion of each scheduling lookup rules out
every peer index. `FramedFinish` holds because a returned target slot
already has a returned source slot. These facts instantiate the checked
`LocalSimulation.schedulerAdequacy` theorem.
[Scheduler adequacy](pldi25-scheduler-adequacy.md)

The theorem starts with the Reserved state supplied as a premise. Entry
allocation and retag have their own proof. The simulation is model-local
and no-fork, with no live peers. General callees, multi-slot interference,
the Iris interpretation, and contextual refinement remain open at this
interface.
[Entry allocation](pldi25-example18-entry-allocation.md)

## Frozen artifact

The [PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, the protected example
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–136`
gives the two calls, activation, source-only store, free, and return.
`simulation/closed_sim.v:35–54,629–693` gives the step, stutter and
installed-body continuation cases. `simulation/adequacy.v:42–75,216–235`
gives source completion and fair-divergence transfer.
`tree_borrows/logical_state.v:320–349` gives the call ownership and its
interpretation in the runtime state.
