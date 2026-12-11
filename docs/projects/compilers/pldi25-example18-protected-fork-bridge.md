# Protected Example 18 caller steps in the growing pool

The bridge uses the physical `Fork.Step` relation from the finite-tree
development. `AtCaller` reads slot zero and the shared state from each
original pool. The caller interface is the existing `PhysicalCallerFor`
from the fixed-pool adapter, instantiated by
`Readers.Loop.Scoped.Protected.physical_caller`. It supplies target
progress, a ranked selected step, preservation of permitted peer places,
paired peer overwrite transport, and the caller return clause.

- `match_certified_birth` inverts an actual selected peer fork. It takes
  one source step at the same slot, splits the disjoint policy, and
  identifies the exact parent and appended child slots on both sides.
  `caller_at_birth` preserves any slot-zero phase because the full
  shared states and old slot-zero lookups are equal. In the live phase
  this preserves the actual Reserved child protector, its read
  certificates, and the parent frame at the projected close state.
- `protected_local_step` uses the checked local protected caller before,
  during, and immediately after the child call. Any actual selected
  target edge is non-spawning and matches one physical source edge,
  preserving bytes and borrow trees outside the protected child block.
  `close_caller` exposes the operational release, child owner erasure,
  the resumed parent phase, and unchanged other slot lookups.
- `project_caller_safe` replays an ordinary singleton schedule at slot
  zero of the actual source pool. Reachable physical source safety
  supplies an edge at the replay endpoint. `ReplayNoFork` requires
  that an actual edge there have an empty spawn list, giving the
  ordinary singleton safety required by the fixed-pool caller.
  Under that premise, `caller_progress` gives an actual target edge and
  `caller_step` replays the source match on the original pool, retains
  unselected lookups and the caller's byte/tree frame, and strictly
  decreases the physical rank when it omits a source edge.
  `caller_returns` reads the parent call exit and publication
  observation from the actual states at a returned slot zero.

The checked client uses the live heap of the existing aliased reborrow
client. At slot 1 a peer forks and a fresh slot 3 returns empty. Slot 0
then closes the live child scope with its implicit read and resumes
the parent. Slot 1 discards poison and also returns empty. Both peer
returns are observed on both physical pools. The birth has empty peer
scripts and footprints. The fixture starts with a live protected caller
and retains the loop slot.

Full adequacy from literal entry still needs closure of `ReplayNoFork`
for the protected caller through all singleton source replays,
including the tail governed by the protected `g` certificate. The
growing-tree invariant also needs to admit the protected caller's phase
at the literal-entry handoff and use its overwrite transport for each
disjoint peer prefix and loop write. The current tree invariant uses
the straight-line alias caller at these points. The bridge proves the
selected-step and birth facts without invoking either mixed-pool
adequacy theorem. It provides no mixed fair continuation theorem.

The frozen PLDI25 Coq archive has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Paths below are relative to `coq_artifact/simuliris/theories`.
`tree_borrows/expr_semantics.v:460–488` gives binding, dispatch, fork,
and the explicit call events. `tree_borrows/bor_semantics.v:965–977`
performs the initialized-protector read before removing the call ID.
`simulation/language.v:506–522` replaces the selected thread and
appends children. `simulation/closed_sim.v:679–693` uses the related
function bodies for closing an arbitrary related call.
`simulation/fairness.v:127–162,202–207` and
`simulation/fairness_adequacy.v:679–692` give the broader fairness
boundary.

[Theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Tree/ProtectedBridge/Thms.lean) · [Finite-tree adequacy](pldi25-example18-fork-tree.md) · [Protected callee and call framing](pldi25-example18-open-call.md)
