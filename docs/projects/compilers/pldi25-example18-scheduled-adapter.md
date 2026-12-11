# Example 18 scheduled suffix adapter

The proof-track seam after #7654 now has a checked scheduled/activation
correspondence at the initialized pointer handoff.

`scheduled_pointer_suffix_iff` proves both directions between
`Entry.Scheduled.Step (Program.denote table)` and the installed
`Activation.Step (Program.denote table)` on `pointerStart`. The forward
direction uses source safety and `Entry.Scheduled.restrict_run`. The reverse
direction uses `Entry.Scheduled.lift_run`, so every actual scheduled suffix
has exactly the replay shape consumed by the framed Iris simulation.

`ready_eq_framed_pointer` identifies the physical post-prologue ready pool with
the `returned := var returned` frame around `pointerStart`.
`framed_pointer_physical_run` lifts the checked installed write-copy, public
copy, EndCall, and return Activation replay through that frame using the shared
frame lifting lemma.

`framed_active_step` now lowers a quantified `Entry.Scheduled.Step` selected
from the caller-framed active pool to the corresponding slot-zero
`Activation.Step`, using the actual one-slot shape, canonical running witness,
and reachable activation safety. `ready_framed_active_step` instantiates this
adapter at `Guarded.EmptyMain.ready`, so the first actual scheduled step is
covered.

The final caller-frame return bind is deliberately outside this active-step
theorem. The full empty-main theorem remains open. The remaining composition
must iterate the adapter over the active prefix, split the final caller-frame
bind, apply the framed finite eliminator to that suffix, lift its actual source
`Replay`, prepend the source prefix, and expose the observed return. No
canonical source suffix is introduced here.

Frozen artifact SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.

## Returning schedule boundary

`WriteCopy.Example.final_bind_iff` inverts the concrete `Entry.Scheduled.Step`
from the framed done pool. It identifies the only transition as the caller
let/bind and proves its successor is `done`. `framed_done_return` consumes an
arbitrary returning schedule at that pool, proving the schedule is exactly one
slot-zero bind and the observed result is `.val [.integer 0]`.

The nine-selection EmptyMain prologue remains a separate program-table
certificate. Its installed `f` body is `Guarded.EmptyMain.callee`, which
returns its argument after the protected store. The checked composite framed
suffix uses `Program.denote table`, whose installed `f` body includes the
write, public copy, EndCall and returned value. The two table entries are
therefore not definitionally the same function, so the current artifacts do
not support a sound end-to-end arbitrary-schedule theorem from EmptyMain
without an explicit table-equivalence or a new combined client. This PR lands
the reusable final-bind characterization at the exact handoff.

## Combined empty-main table

The `Example.Combined` client defines one installed table containing
`Guarded.EmptyMain.main` under `main` and `WriteCopy.Example.function` under
`f`. `Combined.prologue` and `Combined.reach_ready` replay the actual nine
allocation, reference, InitCall, retag and discard selections under that one
program. The proof uses only the `main` lookup. The `f` call is still the
running expression at `ready`, so no `f` body is selected during the prefix.
`Combined.f_lookup` proves the reached suffix lookup agrees with the checked
WriteCopy table.

The existing `framed_pointer_sequence` and `framed_pointer_physical_run` are
parameterized over `Program.denote WriteCopy.Example.table` in their Iris
world and step relation. Transferring them to `Combined.program` requires a
lookup-indexed step relation lemma for every active suffix redex. This PR
lands the combined prologue and exact lookup interface without claiming that
transfer or the original EmptyMain program's adequacy.
