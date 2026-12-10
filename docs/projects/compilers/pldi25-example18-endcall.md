# PLDI 2025 Example 18 call exit

The optimized program is the target. After the calls to `f` and `g`, the
unoptimized source alone writes zero through the already activated mutable
tag. Cleanup frees the local pointer cell, publishes the external scalar, and
discharges the singleton logical protection. Both sides then evaluate
`EndCall c;; #[]`. `Example18.post_g_suffix` matches the whole literal
suffix through the return of the empty value. `post_g_suffix_in_pool` lifts
it to one selected slot.
[Lean suffix theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Suffix/Thms.lean)

## Frozen sources

Paths and line numbers below are relative to
`coq_artifact/simuliris/theories/tree_borrows/`. The ZIP is pinned at SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,77–145`
  gives the programs, function-entry retag, paired activation, the unknown
  calls, the source-only store, and the cleanup at lines 126–136. The proof ends
  with a call to `log_rel_adequacy` for `ctx_ref` at lines 139–145.
- `expr_semantics.v:460–463,486–488` gives `LetPS` and `EndCallBS`.
  `lang.v:364–373` composes the memory expression step with the borrow step
  on the same event. The expression step returns poison and spawns no threads.
- `bor_semantics.v:448–500,547–553,839–878,970–977` specifies the initialized
  entry snapshot, the nonchildren-only accesses under the live call set, and
  removal of the call after those accesses. An initialized Active entry
  schedules a write. Other initialized entries schedule reads.
  `defs.v:25–49` supplies the initialization, activity and cousin constraints.
- `trees_equal/trees_equal_endcall_law_2.v:231–299` matches the protector
  accesses. `trees_equal/trees_equal_endcall_law.v:1160–1181` preserves the
  forward relation under call removal after those accesses.
- `logical_state.v:141–172,320–349,798–822` distinguishes the operational
  call set, logical call payload, private heaplet witnesses, pure state
  relation, and authoritative Iris interpretation. The membership implication
  from `call_set_interp` runs from a logical entry to a live call and an
  operational protector at the owned location.
- `step_laws/steps_opt.v:33–41,422–432` publishes the unique tag and deletes its
  logical protection entry, yielding an owned empty call payload. In
  `step_laws/steps_refl_endcall.v:25–95`, `sim_endcall_own` uses source-pool
  safety to obtain the exit, matches the target step, deletes the empty token
  from the authoritative map, and maintains the other interpretations.
- `expr_semantics.v:403–407,498–504,511–528` gives the recursive heap
  write, the existing-cell premise, and deallocation of the entire allocated
  range. `bor_semantics.v:547–572,918–926,957–964` checks the positive-size
  tag access and deallocation's implicit write and live strong protectors.
- `step_laws/steps_prot.v:352–403` uses the source heaplet and ensuring access
  to obtain a successful write, then precomposes the new source relation with
  the existing forward relation. `logical_state.v:400–430` gives the unique
  Active heaplet's immediate-child and cousin constraints.
  `loc_controlled_laws.v:2201–2251` derives the write shape.
  `trees_equal/trees_equal_transitivity.v:594–615` proves the general
  transitivity lemma. `step_laws/steps_local.v:516–568` matches local frees.
  `logical_state.v:1253–1266` relates equal integers.

## From the source store to publication

`Example18.store_protected_zero` takes the literal one-scalar write after
the pointer copy and dereference. The source heaplet supplies an allocated
cell, the unique Active private witness, singleton ensuring access, Disabled
immediate children, and the allowed cousin states. Source well-formedness
supplies unique numeric tags, realized ancestry, and initialized Active local
entries. It excludes initialized live-protected foreign entries at the
written scalar. The proof derives a successful `ProtectedWrite.write` and
combines `WriteBS` with `WriteIS` through the same address and numeric tag.
The result is poison with an empty fork list. The anonymous let takes one
more step.

The checked asymmetric-write leaf relates the new source tree to the old
source tree. The composition at the written offset uses the old forward
relation's target witnesses. Strict descendants have a shared disabled
ancestor. A changed lazy cousin is literally Disabled in the source and
pseudo-disabled in the target by the related live Active writer. Witnesses
needed by the original relation at unchanged entries are preserved, or a
shared disabled ancestor supplies the relation. Outside the written offset
the effective entries are identical. This gives the forward whole-block
relation and keeps the heap domain, freshness counters, call set, and owner
map in `StateRel`. The written location uses its private witness until
publication. Source well-formedness and the exact initialized protector
footprint survive the store.

`Example18.store_free_publish` takes the two local heaplets for the separate
one-scalar pointer-cell allocation. Each free performs the implicit write
and passes the strong-protector check before deleting the cell and tree.
Each pending let discards poison. The source reaches `exit call` in four
steps and the target in two. The external location is still allocated and
contains zero on both sides, so the integer clause supplies the exact
`PublicAt` required by `publish_singleton`. The theorem supplies the
published byte, empty token, forward state relation, source well-formedness
and unchanged external `ActivatedRetag` footprint to `match_published_exit`.
[Lean prefix theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Prefix/Thms.lean)

## Checked obligation

`publish_singleton` takes related heaps and blocks with a singleton logical
call payload and a scalar relation at its location. It publishes the tag,
empties the payload, and reestablishes the public/private heap clauses. Any
private witness lost by this update was for that scalar. Cross-call tag
disjointness keeps the other calls' private witnesses available. The runtime
protector still participates in the next snapshot.

`match_published_exit` derives liveness from the interpreted empty token.
Source well-formedness supplies initialization at the writer and Active,
initialized ancestors. It rules out initialized cousins with live protectors.
Unique tags and the runtime retag
footprint give exactly one write at the scalar and an empty snapshot at every
other block and signed offset. The singleton plan covers the snapshot.
The forward relation transfers the scheduled access and its constraints to the
target. Any successful covering plan yields the same explicit entries,
including entries materialized at the skipped child. This is the sparse
singleton instance of the frozen fold, where empty visits have no effect.

The actual `HeadImpureS` instance combines literal `EndCallBS` with
`EndCallIS`, including its permission changes. The exit produces the pending
anonymous let of poison on each side, then `after_exit_step` gives the
empty-value continuation. The paired exit has one source reduction for every
target reduction at the site. Both heaps, freshness counters, common call set,
forward block relation, all public or private heap evidence, and the remaining
logical calls are accounted for by the successor relation. The pool lift
replaces the selected slot on each side and preserves every peer's relation.

This uses the forward relation from the asymmetric protected-write increment
and the activated sparse protector-end match. The local match and pool lift
use the finite no-fork interface. [#5959](https://github.com/hiloopai/silmaril-lean/pull/5959)
[#6023](https://github.com/hiloopai/silmaril-lean/pull/6023)
[#5911](https://github.com/hiloopai/silmaril-lean/pull/5911)

## Checked post-g suffix

`SuffixStep` uses the prefix and exit heads under the same concrete primitive
context, with an empty fork list. `prefix_steps_to_suffix` embeds the checked
store and local cleanup trace. `suffix_step_exit_iff` gives exactly the
`Step` reductions at the literal `EndCall` continuation, so the permission
fold and call removal are handled by `match_published_exit`. Both fragments
use the same pure `LetPS` rule.

`post_g_suffix` proves target progress at each site and matches every
concrete target reduction. Any free reduces to the pending let of poison
and deletes the same pointer cell and block. Any step of that let reaches
`EndCall` in the resulting state. The source uses three steps for the
target free, then one each for the free let, protected exit and final let.
Any final let returns the empty value in the same state. The final
relation retains the public scalar and erases the empty logical call token.

The pool theorem quantifies over every four-selection target run of the
chosen slot. It returns a six-selection source run of the same slot,
an empty value in each selected slot, and the new `PoolRel`. Other slots
retain their evidence. The caller supplies the chosen thread relation's
evidence for the two empty values.
[Lean exit theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Thms.lean)

## Scheduler premises

The selected-pool result schedules a single slot throughout. To apply the
separate `LocalSimulation.schedulerAdequacy` theorem to interleaved
executions, a caller needs a `LocalSimulation` for all slots with an
interpretation preserved by their steps, its `Related` and source
`PoolSafe` premises, a decreasing rank on target steps matched with zero
source steps, and `FramedFinish` for source-only completion after a target
return. [Scheduler theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Scheduler/Thms.lean)

## Remaining path to contextual refinement

- The prefix starts at the literal source store after the copy and
  dereference of `x`, paired with the target's literal free. The history
  obligation is to reach that point from retag, paired activation, and the
  unknown calls. At this point the caller supplies the forward state relation,
  source well-formedness, `ActivatedRetag` (the strong Active writer and
  exact initialized operational footprint), `ProtectedScalar` (the pure
  ownership and shape facts), the matching numeric tag, the separate
  `LocalCleanup` heaplets, and the actual target heap lookup of integer zero.
  The abstract scalar relation needs its integer-zero instance.
- The general `trees_equal_remove_call` still needs preservation for implicit
  reads and multiple ending tags at one byte. The ownership bridge still
  needs the Iris ghost deletion, public call IDs, taint, tag/location control,
  and well-formedness preservation from `steps_refl_endcall.v:46–95`. The
  pure payload and heaplet view cover the liveness, disjointness and
  public/private clauses used here.
- The checked open-call fragment carries the ownership, heaplets and
  protector footprint through the two call continuations with admitted
  public effects. General callees still need the open-call interpretation
  across every reduction and schedule, including forks. The frozen proof uses
  `simulation/closed_sim.v:open_to_closed_call`,
  `simulation/adequacy.v:slsls_adequacy`, and
  `tree_borrows/adequacy.v:log_rel_adequacy` to pass from the logical
  relation to `ctx_ref`.
  [Open-call framing proof note](pldi25-example18-open-call.md)
