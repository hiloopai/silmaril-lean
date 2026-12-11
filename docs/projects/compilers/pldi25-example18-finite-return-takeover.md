# Example 18 finite return takeover

The guarded write-copy proof now quantifies over the returned target value in
`Composite.WriteCopy.Example.finite_return_refinement`. Its finite postcondition
contains the literal target result, so the proof derives
`value = [.integer 0]` from the observed returned slot. The same guarded
simulation post supplies the source replay, endpoint `StateWF` facts, and dead
protector evidence. `finite_sample` applies the result to the checked seven-step
singleton schedule.

The guarded initializer still consumes the actual nine-selection allocation,
open-call, and function-entry-retag proof from `Guarded.EmptyMain.entry_initializes`.
The exported finite theorem starts at the initialized singleton handoff used by
that Iris simulation. Its replay endpoint is the installed write, public copy,
physical `EndCall`, and public return endpoint in `done`.

This proof-track fragment makes no claim about arbitrary contexts, concurrent
interleavings, divergence, whole-program adequacy, or deallocation. The empty-main
scheduled prologue is retained as an initialization premise. Extending the pure
replay conclusion across that prologue requires a frame-level correspondence for
the caller's anonymous `returned` let and remains separate from this theorem.

The frozen artifact is pinned by SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
See [#7444](https://github.com/hiloopai/silmaril-lean/pull/7444) and the
[guarded proof](../../../Silmaril/Proofs/Semantics/Rust/TreeBorrows/PLDI25/Example18/OpenCall/Context/Coherent/Pool/Growing/Ownership/CallResource/Simulation/Composite/WriteCopy/Example/Guarded.lean).
