# PLDI 2025 Example 18 local allocation

`Example18.Entry.Allocation.allocate_local_pointer` derives the initialized
`PointerCell` and private view by running the frozen one-scalar `new_place`
on both sides. `init_allocate_retag` composes call opening, local allocation
and initialization, and the checked retag through the literal call to `f`.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Allocation/Thms.lean)
[Entry retag](pldi25-example18-entry-retag.md)

## Frozen sources

Tree Borrows paths are relative to
`coq_artifact/simuliris/theories/tree_borrows/`. The frozen ZIP has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:9–20,39–44,59–96`
  opens the call, runs `new_place`, binds its returned place, uses
  `retag_place`, then enters the call to `f`. The optimized program is the target.
- `examples/lib.v:7–21,36–65` fixes the size to one scalar and expands
  both macros. `step_laws/steps_local.v:323–375` matches the allocation
  and establishes the local heaplets, initially containing poison.
- `expr_semantics.v:326–330,403–407,417–441,460–463,505–510` gives the
  poison initialization, heap write, selector, let and allocation rules.
  `locations.v:14` makes the block identifiers positive.
  `coq_artifact/stdpp/stdpp/fin_sets.v:42–43` selects from the finite set
  via its elements. `coq_artifact/stdpp/stdpp/infinite.v:80–119` folds
  maximum over the successors of the occupied blocks with seed 1.
- `bor_semantics.v:502–514,882–889,918–926` installs the unprotected
  root with explicit initialized Active at offset zero and Disabled as
  its default. Allocation uses and increments the next tag. The following
  ordinary write performs the access through that root.

## Checked entry

The allocator's block is the least positive strict upper bound of all
occupied blocks, even if their identifiers have gaps or their offsets are
negative. Finite heap support gives a witness for this selector. Equality
of the heap domains gives the same selector on both sides. State
well-formedness then rules out an existing borrow tree at that block.

The allocation step inserts one poison scalar and the fresh root. The
named let substitutes the returned place into the write. The existing
sparse borrow write checks the tag and retains its explicit Active entry.
The heap write stores the incoming pointer, and the anonymous let returns
the allocated place. The proof derives the exact singleton heap domain
and unprotected runtime root, the private heaplet in the new view, the
forward state relation and well-formedness on both sides. The incoming
referent and older tags retain their evidence. The new root has no
protector, so the freshness fact from call opening survives the allocation.

The full entry theorem starts from a related pair of well-formed states
with the incoming singleton referent root on each side. Its twelve steps
per side include the outer binders for the call id and local place and
the `retag_place` binder, in addition to the checked operational stages.
It returns the exact Reserved frame and literal expressions at `f`.

## Bounded composition

`Example18.Entry.run_example18` starts at the two literal entry expressions,
runs the twelve steps to `f`, consumes `Callee.resume_example18` for the
admitted calls and paired activation, and reaches the literal post-`g`
suffix. The suffix matches every target step through publication, call
exit and the final empty result. The entry and call portions provide
selected-thread runs.
[Lean statement](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Complete/Thms.lean)
[Ranked callees](pldi25-example18-ranked-callees.md)
[Post-g suffix](pldi25-example18-after-g.md)

Both incoming states must be well formed and related, with a singleton
referent root, a related public referent scalar, and ownership tags below
the source counter. The call premises provide a related program table
for the admitted grammar, source lookups for `f` and `g`, and related
arguments. Each allowed store must be a public, one-scalar access in the
initial states that leaves the borrow tree intact, on a block distinct
from the incoming referent. Fresh allocation excludes any allowed store
at the new pointer cell. The fresh call leaves old protector activity
unchanged, so those write certificates transport to the Reserved state.
The scalar relation must relate integer zero to itself.

## Singleton scheduler from InitCall

`Example18.Entry.Scheduled.init_call_adequacy` starts at the two literal
InitCall expressions. It derives a deterministic twelve-step `Prefix` on
both sides and constructs the `PhaseScheduler.Model` and its Reserved
frame from the allocator and retag results. The write policy is transported
from the initial heaps to that handoff.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Thms.lean)

The combined runtime uses the same evaluation contexts and no-fork pool
steps. Its three additions to `Activation.Step` are InitCall (step 1),
singleton allocation (step 3), and function-entry retag (step 10).
Activation already covers the named lets (2, 4, 7, 8), the poison-discard
lets (6, 12), the local pointer copy (9), and the writes (5, 11).
`primitive_unique` proves agreement of the expression and physical state
for every combined step at a checked entry input. The proof uses the
unique evaluation focus, the heap-domain selector's uniqueness, and the
functional outcomes of the checked head rules. `step_coverage` proves
that an added entry event and an enabled Activation step cannot compete
at the same input.

The refinement uses the existing source pool safety premise at the
derived Reserved continuation. It then proves safety from both literal
initial pools, matches every target return with the observed empty source
return and public final state, and transfers fair divergence. A fair
round crossing the handoff is split at the step boundary, and only
slot zero is scheduled. Related initial states, singleton incoming roots,
ownership bounds, related arguments and values, admitted callee tables,
and disjoint public-store certificates remain explicit.

## Source safety at the literal entry

`Example18.Entry.Scheduled.init_call_refines` takes source `PoolSafe` at the
literal InitCall pool in the combined runtime. The twelve checked source
steps reach the derived Reserved pool. Every finite schedule from that
pool preserves a source syntax that admits the two literal calls with
their original arguments, anonymous lets, results, and the local memory
operations. The program relation supplies a body in this syntax for each
successful call dispatch. Every evaluation focus in this syntax belongs to the
Activation fragment.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Scheduled/Safety/Thms.lean)

The proof appends each reachable post-entry schedule to the twelve entry
steps and uses initial safety to obtain a combined successor. It then
uses the grammar to identify this same successor as an Activation
transition. This derives the handoff
safety used by the ranked singleton theorem. The observation result
matches target returns and transfers target fair divergence to the source.

`source_return_iff` also compares observations of the two source runtimes
in both directions. Removing the forced prefix of twelve slot-zero steps
leaves an Activation schedule with the same return and final physical
state. Prepending the prefix to such a schedule recovers a return in the
combined runtime. The comparison uses the related programs and the checked
prefix.

The source-side safety orientation follows `simulation/behavior.v:15–25`.
The call-body restriction uses the source-indexed program interpretation
at the two admitted arguments, following `simulation/gen_log_rel.v:26–34`
and `simulation/closed_sim.v:629–693`.
