# Which uniformity hypothesis does SSA-v2 soundness need?

[**Neel Krishnaswami**][notice] proves standard SC and non-atomic
release–acquire soundness with unrestricted loop uniformity enabled
at `false`. **For arbitrary judgements, his theorems still
assume pool uniformity if the rule is enabled at `true`.** The
new route also restricts whole-lock acquisition and effect
transfer. The choice between the two proofs depends on the
*entire* rule set.

| Import under `Silmaril.SSA` | What it adds to the [earlier 113-rule collection](krishnaswami-1eb1e67f.md) |
| --- | --- |
| [`Krishnaswami93091d3d.Thms`][seen] | An observer that remembers disclosed names. |
| [`Krishnaswami2a3fbcd1.Thms`][back] | The false-flag theorems in both memory models. The first backward simulation. |
| [`Krishnaswami4648594c.Thms`][inv] | The heap, binding and action proofs. A revised invariant for the source of the simulation. |

Each import includes the preceding ones. [`KrishnaswamiCurrent.Thms`][current]
selects the latest collection. Use a numbered import to retain
the same public declarations as the collection grows.

## Two routes from an equation to both schedulers

Let `R b k` mean rule `k` is enabled at Boolean flag `b`.
An equation carries a flag. A typing carries a mode and uses
rules at `false`. The effect-transfer rules use the flag of
the **equation** they consume. The table lists sufficient
conditions. Whether the second proof can dispense with the
acquisition and effect restrictions remains open.

| Standard judgement theorem | `fixUnif` needs pool uniformity when enabled at | `acquire1` | `eqEffectReg` and `eqEffectLab` |
| --- | --- | --- | --- |
| `sound_std`, `sound_ra_std` | Either flag | Allowed | Allowed |
| `sound_std_unifTrue`, `sound_ra_std_unifTrue` | `true` only | Exclude at both flags | Exclude at `true` |

The second route proceeds in three steps.

1. At [`c89fc0e2`](krishnaswami-unif-false.md), a **derived false
   equation** holds on standard SC pool runs. The proof passes
   through equality of typed threads. This result needs no
   uniformity hypothesis even when the rule is enabled at `true`.
2. To interpret **every judgement**, use
   `SSA.Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue`. Disable
   `fixUnif` at `true` or prove the required pool property.
   An independent proof of all derived false equations can
   replace the two restrictions via `sound_std_ofFalse`.
3. At [`75aa5910`](krishnaswami-ra-unif-false.md),
   `SSA.V75aa5910.RAV.sound_ra_std_unifTrue` transports the
   interpretation after erasure. The accompanying partial
   and total triples use the physical RA scheduler.

Silmaril’s [paired client][client] disables `fixUnif` only at
`true` and uses the second row. Its equation may have **either**
flag. With the same precondition, a total typing of the program
on the right and an exit returning the full obligation, it gets
**total triples on both schedulers for the program on the left**.
It uses SC soundness to transfer hereditary validity along
the equation, then applies the two closed scheduler theorems.
It needs no typing proof for that program at total mode. The
[earlier client][client-old] uses the first row. Neither result
equates the two sets of observations. The [atomic CAS
results](krishnaswami-1eb1e67f.md#what-carries-over-to-compare-and-swap)
have separate hypotheses and give partial triples.

## Why the observer versions matter

Standard pool uniformity compares loops whose feedback map
can forget names. [F0](krishnaswami-unif-left.md) already
transfers forward infinite marked observations when the loop
thread leaves after finitely many steps. Keeping it present
requires more work. The successive versions in refinement
§4.15 change which states and runs can be related.

| Source | Krishnaswami’s result | Limit |
| --- | --- | --- |
| [`93091d3d`](krishnaswami-pool-lazy-seen.md) | The observer remembers names made or mentioned on labels. Binding a name supplied by a label requires a support of the current state omitting that name. | Being unseen is necessary and may be insufficient. An externally hidden set constrains thread and publication labels separately. |
| [`2a3fbcd1`](krishnaswami-pool-lazy-back.md) | The first backward relation uses a ghost recording entries and their roots. `back_inf_of` transports infinitely many marked moves conditionally. The second move of a binding and publication can leave the target in place. | Both transition simulations and an initial target for the chosen list are hypotheses. |
| [`35c1ddb8`](krishnaswami-pool-lazy-back13.md) | Assembles the heap, simulates a base action, updates the relation on binding and chooses one binding list for a sequence. | Binding with its entire move is still open. The revised free set invalidates unconditional enlargement of the source’s known names. |
| [`4648594c`](krishnaswami-pool-lazy-inv.md) | Removes the roots and the requirement that all remembered entries stay live. `LzBack.iff` separates the target relation from the source invariant. | Invariant preservation and the two transition simulations are three separate propositions. |

### Three independent tests in Silmaril

- [First disclosure](krishnaswami-pool-lazy-seen.md#first-disclosure-across-a-run)
  excludes names mentioned or made on an earlier move from later
  binding targets. Forgetting a value in the heap cannot erase
  this history.
- [Fixed target and growing knowledge][enlarge] gives an exact
  test at `35c1ddb8`. If the source’s known set grows to `D₁`,
  every name in `target.free ∩ D₁` must already belong to the
  liberal observer’s free set. The example violating the test
  makes no reachability claim.
- [A reachable destroyed lock][destroy] fails the older
  `BackInv.pcIn` for every assignment of roots to the recorded
  names. After the two steps the new invariant holds. This
  complements Krishnaswami’s manuscript example of a child
  joining the grandchild it forked. The result refutes the
  historical inclusion. Full uniformity remains open.

## What remains of the backward simulation?

At `4648594c`, the [run theorems][transfer] use a sequence
of transitions with empty outboxes and known names.

1. `backInv_of_seq` needs the initial invariant and the
   unproved preservation property `BackInvOk`.
2. `back_inf_of` requires `BackInvAt` at **every** index,
   infinitely many marks, safe actions, one binding list with
   `PrAt` throughout, and a target initially in `LzBackT`
   **for that list**. It also assumes both `BackStepOk` and
   `BackMoveOk`. The conclusion transfers infinite marked
   observations to the target beside the liberal observer.

At `35c1ddb8`, `prAt_of_seq` obtains the list from an output-free
sequence with initial bindings apart from the waiting names.
Silmaril’s [independent theorem for observer moves](lazy-prophecy.md)
gives an exact entry condition for a common list and proves the
recorded list eventually stabilizes. Its twelfth-pass transfer
still assumes both simulations and a compatible initial target.

### Can the target be constructed for the predicted list?

**Yes, at a fitting handoff with the required separation.**
Import Silmaril’s independent
[`Silmaril.SSA.LazyTarget.Thms`](lazy-target.md). In
`SSA.V4648594c.SC.Pool.Entry`, `target_of_seq` chooses a
single list and constructs an initial target in `LzBackT`
for that list. The target uses the same whole resource,
renames the resumed pool and places its peers alongside the
old observer threads. The proof needs the entry facts, an
ordinary first state with empty ghost, empty outboxes throughout,
the old observer product and separation of IDs and tokens.

For a known first handoff, `related_of_known` uses the initial
source invariant. Two sets of keys must still avoid the old
observer’s private names. They are the pool’s run-token keys
and those of its rest slot. The resulting state satisfies the
full `LzBack` relation **at index zero**. The [peer example](lazy-target.md#a-fitting-handoff-with-peers)
checks a nonempty list and a genuine renaming. Establishing
the entry facts at every round, a target satisfying `Start`
at the required boundary, and preservation along the run
remain separate obligations.

### What changed in the manuscript?

[The manuscript at `1e82f20e`][editions] adds the fourteenth
reading of §4.15 with **no Lean changes**. It proposes a stop
guard on `LzThr.out`, five invariant clauses (`privThr`,
`parkRest`, `parkLk`, `parkPriv`, `bdWait`) and token agreement
at the middle of a binding (`ShownAt`). A pool can step there
before the next quiet move. Token agreement alone has yet to
be shown sufficient. The proposed `back_inf` would choose the
list and apply to any initially related target. The entry
construction above answers the list-dependent existence
question under its stated premises.

### Which proposed guards still need proofs?

The [next two readings][editions] also leave the Lean tree at
`4648594c`. At `5ec76cfa`, Krishnaswami identifies seven failures
of the proposed preservation statement on arbitrary states satisfying
its premises. He reports no failing reachable state for these cases.
He requires agreement of the shown tokens before and after a rest
move, `ShownAt` after the move and `SafeActs` before it. Six further
clauses constrain waiting names, parked run tokens and thread IDs
(`shWait`, `cpRun`, `deadRun`, `tkFree`, `gFree`, `restThr`).

At `306d3868` he identifies three additional obligations. Stage
**S5** of §4.15 must relate the rounds run beside the lazy
environment to a run beside the original one. It renames
the temporary names as they are made. Stage **S6** needs a
related target at the resulting boundary.

| Proposed repair | What needs justification |
| --- | --- |
| Require the move’s announced names `N` to be in `seen` afterward. | The move can announce a name beyond those made or disclosed. If it is a future binding target, merely enlarging the source’s known set can break `BackLib.free`. Show that S5 can still construct the required run under the restriction, or exclude the offending bindings by a proof about the whole run. |
| Require `HeapOk` for the part shown after a move, including the intermediate state of a binding. | Matching the tokens leaves the heap unconstrained. Show that the heap and token joins together define the full target state. |
| Forbid a pool run token at an old thread’s ID (`libTok`). | Establish this initially and preserve it when the environment takes an old thread’s result. |

Even at a quiet label, the rest thread `s` may correspond to a
different target thread `ρ s`. The counterexamples motivate
stronger hypotheses for intermediate statements. They leave
standard uniformity undecided. These manuscript revisions
add no preservation proof to this import.

### Manuscript addendum of 17 December 2026

At [`acc83fbe`][editions] Krishnaswami adds four further conditions
in §4.15. The Lean inventory is unchanged.

- Require the support of the whole state to lie in the known
  names. Fitting together with a freely chosen shown part does
  not entail this inclusion.
- When a label gives no name, require the shown parts before
  and after the move to be the actual ones. Otherwise the two
  sides may disagree on which form of a stop is applicable.
- At **every** stop in a rest move, require the part left behind
  to contain no token for an entry created by the rest. If the
  thread is missing from the pool table, the target can otherwise
  keep a token the source loses. **Compatibility of this guard
  with S5 is also open.**
- Keep IDs of pool threads distinct from all entries created by
  old threads (`libPrivThr`).

The remaining obligations include partial equivariance of
finite scripts, confinement, simulation of the remaining
steps and moves, endpoint and divergence transfer and both
directions of full uniformity. See the [ledger](current.md#uniformity-and-loop-simulation)
for independent sufficient conditions and the [base calculus](current.md#remaining-proof-questions)
for the separate §1.9 and weakening questions.

## Audit each edition

| Lean pin | SSA modules | Public names with source ranges | Definition values | Other required helpers |
| --- | ---: | ---: | ---: | ---: |
| `93091d3d` | 927 | 20,640 | 3,278 | 386 |
| `c89fc0e2` | 929 | 20,648 | 3,278 | 386 |
| `75aa5910` | 930 | 20,651 | 3,278 | 386 |
| `2a3fbcd1` | 933 | 20,753 | 3,291 | 386 |
| `35c1ddb8` | 938 | 20,836 | 3,300 | 415 |
| `4648594c` | 938 | 20,837 | 3,302 | 415 |

Both indexed judgements and all 226 of their constructors
are checked separately at each pin. The 29 additional helpers
at `35c1ddb8` belong to the slot indices `LIx` and `RIx`.
At `4648594c`, 17 public declarations are new or changed.
Another 54 depend on them, including ten in three files whose
text did not change. All eight backward modules are checked.
The latest import exposes 3,237 theorem headers in 109 families.

```sh
m=Silmaril.SSA.Krishnaswami4648594c.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cumulative/UnifTrue.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/cumulative/Closure.lean joint-4648594c
lake env leanchecker --fresh "$m"
```

The [source pins and tree IDs][editions] distinguish edits to
the manuscript from edits to the Lean development. The [checker
and reproduction commands][audit] compare each author inventory
with one permanent public import. They translate signatures,
definition values, constructor declarations and required helpers.
A separate transitive axiom audit and kernel replay check the
proofs. No claim of identical proof scripts or elaborator
behaviour is made.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[seen]: ../../../Silmaril/SSA/Krishnaswami93091d3d/Thms.lean
[back]: ../../../Silmaril/SSA/Krishnaswami2a3fbcd1/Thms.lean
[inv]: ../../../Silmaril/SSA/Krishnaswami4648594c/Thms.lean
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[client-old]: ../../../tests/ssa/cumulative/Current.lean
[client]: ../../../tests/ssa/cumulative/UnifTrue.lean
[enlarge]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyBack13/Comparison/Thms.lean
[destroy]: ../../../tests/ssa/lazy-inv/Examples.lean
[transfer]: ../../../Silmaril/SSA/KrishnaswamiPoolLazyInv/Thread/PoolLazyBackRun/Thms.lean
[editions]: ../../../tests/ssa/cumulative/observer-pins.tsv
[audit]: ../../../tests/ssa/cumulative/README.md
