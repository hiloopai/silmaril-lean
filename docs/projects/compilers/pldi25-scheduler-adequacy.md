# PLDI 2025 Tree Borrows scheduler adequacy

The optimized program is the target. The Lean theorem
`LocalSimulation.schedulerAdequacy` starts from related closed pools and
safety of the source under every finite schedule. It transfers fair target
divergence to the source, matches each reachable target main-thread value
with an observed source value, and proves target safety under all finite
schedules. Matching the return can use a source-only suffix. The existing
finite theorem `targetSafeAndMatchReturnsOrSourceUB` gives the corresponding
reachable source UB alternative for safety and returns.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Scheduler/Thms.lean)
[#5911](https://github.com/hiloopai/silmaril-lean/pull/5911)

## Scheduler argument

A `ScheduledRun` presents an infinite execution as consecutive nonempty
`PoolSteps` blocks. A fair run selects every slot active at the start of
each block. This is the round presentation of weak fairness used by
`fair_div_coind`. In a safe pool an active slot is reducible. In the no-fork
semantics only a selection of that slot can change its expression. The frozen
`fair_div_traditional_coind` and `fair_div_coind_traditional` relate the round
presentation to eventual selection of continuously enabled slots.

- `LocalSimulation.matchDivergence` needs the original local simulation and
  source safety. A finite target block matches a finite source block. Each
  target selection uses zero or more source steps at the same index. For a
  slot absent from the source schedule its rank never increases, and it
  decreases strictly if the target selected that slot. Each pool has a fixed
  finite set of slots. If an entire nonempty target block yields no source
  steps, the sum of their ranks strictly decreases. Natural-number
  well-foundedness thus gives a positive source block, even when successive
  target stutters switch between slots. Positive source blocks may reset
  the ranks. Repeating the construction yields source divergence.
- `LocalSimulation.matchFairDivergence` also takes `FramedFinish`. To
  schedule an active source slot with a running target peer, use the next
  target round, which includes that slot. Until the source takes a step
  there, each such round decreases the slot's rank, even if other slots
  have taken source steps. If the target peer has already returned, the
  local `FramedFinish` premise supplies a source-only completion with
  successor shared-state and selected-slot evidence. Its run is positive
  because the source starts as an expression and ends as a value. The proof
  covers the finite list of slots active at the start of a source round and
  ensures each source block is nonempty.

The original `LocalSimulation.finish` suffices for a finite return
observation. Continuing the scheduler after a source-only completion also
requires the successor state relation and selected-slot evidence.
`FramedFinish` states precisely that local obligation.
[Lean contracts](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Scheduler/Defs.lean)

## Frozen sources and remaining premises

Paths and line numbers are relative to `coq_artifact/simuliris/theories/`.
The ZIP SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 frozen artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `simulation/closed_sim.v:35–54` separates a source-only value suffix,
  target-only stutter under the least recursion, and positive source
  progress under the greatest recursion. `simulation/adequacy.v:39–75`
  (`msim_add_val`) frames source-only completion and reinstalls the
  selected slot's simulation. Lines 216–235 (`msim_fair_divergence`) give
  the divergence sublemma specialized here. `simulation/fairness.v:17–46,
  202–207` gives both fairness presentations.
- Example 18 has a ranked per-step simulation for related straight-line
  callees and admitted continuations on a fixed private frame. Its
  selected-slot proof also composes the literal call, activation, and
  suffix boundaries. Scheduling across changes to that frame needs
  phase-indexed local evidence.
  [Ranked callee proof note](pldi25-example18-ranked-callees.md)
  General open-call framing still needs `closed_sim.v:629–693`
  (`open_to_closed`, `open_to_closed_call`). Source safety in the filled
  evaluation context must justify source function lookup. The related
  program tables must furnish the target body and related argument
  substitution, using `prog_rel`, `progs_are`, and `ext_rel`. Return
  evidence must resume the related continuations while framing the shared
  state and peer threads through unknown code. The Lean scheduler has fixed
  leaf step relations and replaces whole slots.
- `simulation/adequacy.v:311–355` (`slsls_adequacy`) still needs the
  `Satisfiable` extraction of the Iris basic updates over `state_interp`
  and the separating conjunction of indexed thread simulations. This
  includes producing the pure scheduler's local match, rank (or another
  well-founded witness), and framed completion from the logical evidence.
  `tree_borrows/adequacy.v:31–64` (`prog_rel_adequacy`,
  `log_rel_adequacy`) initializes the Tree Borrows ghost state and program
  ownership with `sbor_init`, converts `ext_rel` into the result
  observation, and closes open terms using `log_rel_ctx`, `log_rel_func`,
  and related program insertion. These are still needed to conclude
  Example 18's `ctx_ref`.
  [Example 18 proof note](pldi25-example18-endcall.md)
  [#6240](https://github.com/hiloopai/silmaril-lean/pull/6240)
- For forks, `simulation/closed_sim.v:45–53` requires an empty target fork
  list in a stutter and paired fresh thread evidence after a positive
  match. `simulation/adequacy.v:111–155` appends the spawned threads to
  both pools at the same fresh indices and frames the old slots. The full
  scheduler must account for the changing active set and fairness of new
  threads. The paper uses `delays_for` and fair pool steps in
  `simulation/fairness.v`, and the inductive `must_step` and coinductive
  `sim_pool` in `simulation/fairness_adequacy.v:33–60,575–688`. The Lean
  argument works with the existing fixed-length, no-fork pools and a
  natural-number rank for each selected pair.
