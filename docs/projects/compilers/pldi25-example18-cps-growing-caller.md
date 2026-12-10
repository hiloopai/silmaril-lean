# CPS caller adapter for growing pools

`CPS.Growing.At m plan reads` is the growing bridge's existing
`AtCaller (CPS.Phase m plan reads)`. It reads slot zero and the actual shared
states of the two pools. `of_fixed` extracts it from `CPS.Related` after
entry and extracts `AtPrefix` when the literal-entry countdown is positive.
`AtPrefix` uses `PrefixPairFor m (CPS.Phase m plan reads)`. `at_handoff`
consumes its zero-length witness. `activation` consumes the exact
`CPS.Frame m plan reads [] []` after unwind at `m.restFT` and `m.restFS`.

`progress`, `step`, and `returns_observed` instantiate the growing bridge's
generic caller operations with `CPS.physical_caller`. `step` consumes an
actual `Fork.Step` at slot zero, proves its spawn list empty, and replays
the match as `Fork.Finite.Steps` at slot zero in the original source pool.
It preserves every unselected slot and each certified peer byte and tree
outside the plan. An omitted source selection strictly lowers
`physicalRank target 0`. Returns carry the existing `Observes` witness,
including publication and the ended parent call. `local_progress` and
`local_step` use `CPS.advance` directly. Every finite CPS residual before
the activation tail supplies its own progress and exactly one ordinary
source selection.

`peer_effect` takes the existing `PeerEffect` on physical states and the
unchanged slot-zero lookups. It transports the entire caller frame through
a paired overwrite certified by `CPS.Away plan` and
`PhaseScheduler.Peer.Policy`. `peer_append` transports the same phase
proof through `Fork.replaceAndAppend` at positive indices with identical
shared states. The owner map, live protectors and pending scope evidence
therefore stay with the original caller. `peer_birth` accepts the existing
`Fork.Family.Birth program (j + 1) child` certificate.

`three_scope_peer_close` checks paired physical peer births while three
scopes are live, then the original peers' paired writes and a selected
inner close. It checks the three-scope resource proof after birth and
after the write, and the actual matched close keeps both noncaller slots
at their indices. The check starts with a certified three-live CPS close
frame.

## Interface for the growing scheduler

The current `ProtectedBridge.PositionedFrames` and
`ProtectedBridge.growing_operations_in` specialize to the one-reborrow
caller. For CPS, the caller component is `At` or a positive `AtPrefix`,
using `CPS.Programs` for `Tree.runtime m site` or the actual cyclic-loop
program tables. `CPS.Away plan` has to accompany the current and
eventual peer footprints through the existing split policy. The generic
`ProtectedBridge.view_position` applies to the CPS phase where its
legacy spin view is used. The optional spin and parked cyclic views need
the same slot-zero and state equalities in their respective callers.

## Ordinary source replay

`ordinary_replay` takes `CPS.Programs m plan reads` and
`At m plan reads target source`. It supplies `OrdinaryReplay m source`
at the actual shared state. `ordinary_replay_prefix` supplies the same
fact from `AtPrefix m plan reads n target source`, at any countdown.
`literal_replay_no_fork` starts directly at literal source `InitCall`.
`phase_replay_in_state` takes the source thread of a certified phase and
allows an arbitrary replacement shared state. This last theorem speaks
about the spawn list of existing reductions. Progress still uses physical
source safety and a valid caller frame.

The proof follows every actual source-only replay. Literal `f` and `g`
dispatch retain their exact arguments. A plan helper has a call-free body
under any substitution. Its certified retag at one call ID establishes
the call-free syntax of its template, and source let-binding substitutes
only results. The flat `g` certificate admits its reads and stores.
The activation copy, dereference, write, publication and cleanup stay in
the same grammar. At a prefix cut, the ordinary reduction is unique and
an actual selection cannot also spawn at that focus. Induction over the
remaining prefix hands the proof to the certified residual.

`progress_of_safe` and `step_of_safe` consume the existing
`Fork.Finite.Safe m.sourceProgram source`, including at a current state
reached by `peer_effect`. The scheduler can use these wrappers without
supplying a separate replay certificate. Positive-prefix progress,
peer lease transport, view reassembly, and all-slot returns remain
operations of `Tree.OperationsFor` and the cyclic scheduler.

[Adapter theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Thms.lean) · [Finite CPS caller and frozen anchors](pldi25-example18-protector-cps.md)
