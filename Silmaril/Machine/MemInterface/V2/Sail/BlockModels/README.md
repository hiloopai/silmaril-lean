# RA and race policies on completing SSA blocks

These new Silmaril proofs compose [Sail block scheduling](../BlockBridge/README.md)
with the [memory-model comparison](../RaceLadder/Thms.lean).
The [lesson](../../../../../Courses/ConcurrentSSA/Sail/Models.lean)
applies them to Neel Krishnaswami's intrinsically typed λ_iter from
*ssa-v2* (`80df7eaef18731316a51ccf036a32b6eb662b033`).

* `base_iff` characterizes the existing Sail handler observations by
  per-thread native LambdaSSA evaluation and independent global machine
  feasibility. The common outcome retains every return, the ordered word
  including load replies, and the final heap. TSO drains all buffers. RA
  observes the modification-order maximum at each byte.
* `checked_iff` gives exact replay for defined runs. A reachable racing
  offer admits every outcome, even a return outside the normal type of
  the block. Completion never filters the prefixes examined for faults.
  A common projection or type filter on outcomes preserves the inclusions.
* `sc_to_tso`, `tso_to_ra` and `base_to_checked` give the inclusions
  through RA with write/write UB. `ra_to_sc_conflict` and
  `checked_to_conflict` also reach SC with full conflict UB. Horizontal
  inclusions hold for both policies. With no SC-reachable read/write or
  write/write conflict, `drf` and `checked_drf` give equality with SC.
* `sb_no_write_race` analyzes every offered prefix using the instructions
  and environments of the real blocks. The writers always target different
  bytes. `sb_ra` and `sb_sc_writesOnly` therefore separate RA from SC
  with write/write UB even when only both zero returns are observed.
  `sb_conflict_fault` proves the same program has a reachable full conflict.
* The lesson chooses one family of λ_iter terms for **all** models, race
  policies and initial heaps. It also checks the explicit two-thread example.

## Boundaries

The V2 memory blocks use successful untagged one-byte accesses and MFENCE.
There is no atomic RMW, mixed-size access, instruction fetch, abort, fork,
join or lock in their observed language. On RA each ordinary store publishes
its view and each load imports its source view. MFENCE exchanges fence views.
The race policy classifies these accesses as plain. For the race detector,
neither reading a published value nor executing MFENCE adds cross-thread
happens-before. The separate synchronized protocol is outside this block
dialect. No equivalence with candidate-level catch-fire or an upstream race
predicate is assumed.

## Check

```sh
lake build --wfail +Silmaril.Courses.ConcurrentSSA.Sail.Models
```
