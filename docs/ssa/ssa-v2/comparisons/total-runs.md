# What does a total thread guarantee on runs?

**A closed program below a total witness inherits the scheduler’s
total triple. A thread with its own total proof takes only finitely
many internal steps on each run, even beside an observer that moves
forever.** The second conclusion concerns the thread with the proof.
Whether it also holds for every program below that thread is a
separate question.

[Neel Krishnaswami][credit] proposed both results in *ssa-v2*,
`notes/concurrent/total-runs.md` §§1.4, 3.4 and 6 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`. He labels them P1 and P2.
Those passages are unchanged at `b0560279ae0041ad8f793478473b08c933f2d774`.
The following independent Silmaril proofs use his SC pool, scheduler
and ordinal ranks. They leave the five observations and the typing
rules unchanged.

For [hereditary totality](hereditary-end.md), no finite interaction
with a named observer leads to autonomous divergence in a fitting pool.
The closed theorem gives a framed total scheduler triple.

See [Krishnaswami’s X4 at `95e9c8ce`](krishnaswami-pool-levels.md)
for two trees equal on runs that differ in threadwise total safety.
The worked heap example returns with both locks restored even though
the second acquisition violates the level rule.

Import [`Silmaril.SSA.TotalRuns.Thms`][api]. All names below are in
`SSA.TotalRuns`.

## P1 · Closing a program below a total witness

Choose an upper tree `d` for **each** owned world `h` in the
precondition. Prove `Pool.LeRet M sem D c d (h, emp)`. The main
thread starts without tokens. The lower tree `c` is fixed. Both
`d` and the reservation `D` may vary with `h`.

| [Theorem][closed] | What to supply for each witness |
| --- | --- |
| `closed_of_witnesses` | A scheduler `TripleTotal` from `{h}` for the required postcondition. |
| `closed` | A threadwise `SafeDTotRev True` proof at obligation `⊤, ∅`, with a supported return post, no principal stop and a reservation covering `h`. |
| `closed_at` | The calculus premise `SafeAtT` at the initial obligation. The arrow exit separates that obligation from the result assertion `Q`. |

For every compatible frame, the scheduler of `c` cannot fault,
diverge or block. Each exit has a nominally equal representative
that meets the postcondition and preserves the frame. In `closed_at`
the final world post is `Machine.plus (exitPostT Q)`. Separating
the obligation forces the final lockset to be empty.

The [proof][cp] uses [inclusion of closed outcomes](run-cong-closed.md).
Equivariance and no invention of names suffice for ordinary outcomes.
I0, which excludes a defined action with an empty set of successors,
transfers blocking. The two threadwise versions also use W1 and a
nonempty formula type to apply Krishnaswami’s total scheduler theorem.
The reservation of the total proof may differ from that of the order.

In the [`joined` client][client], the witness is immediate return.
[Krishnaswami’s N6 fork and join](natural-order.md) returns the
owned zero cell under every frame. A threadwise join test must
also check a hypothetical nonzero cell. That branch frees the cell
and reads it again. **Every** threadwise partial return and stop
post fails, yet P1 gives the closed total triple.

## P2 · Counting internal steps

In a [system of steps and moves][sys], [`InfSteps L s`][defs]
allows any finite run before each next internal step. That prefix
can include marked and unmarked observer moves. `FiniteSteps L s`
excludes both such infinite work and every reachable state at bottom.
These are the two requirements of §1.4. The proposed T-fin **triple**
in §3.2 additionally requires run validity.

- [`ranked`][steps] applies to a pool with a total rank for each
  live thread, beside any observer.
- `finiteSteps` starts it from `SafeDTotRev True` of a single
  thread with arbitrary posts, level, lockset and token, at any
  enlarged reservation. It needs no I0 or locality assumption.
- `eventually_moves` gives a cutoff on any infinite path of
  transitions. From that index onward, none can be a pool step.
  The cutoff can depend on the path.

In the [proof][sp], an internal step replaces one ordinal in
[Krishnaswami’s multiset](krishnaswami-pool-total.md) by smaller
ones. A move leaves the multiset unchanged. Thus a finite prefix
followed by a step gives a strict decrease in a well-founded order.

**Finite work does not guarantee an open thread will finish.** In
the [`spinning` client][client], a marked observer move takes the
initial pool back to itself. It can repeat forever, leaving even an
immediate return unscheduled. The pool satisfies both `FiniteSteps`
and `Sys.Inf`. P2 gives neither fairness nor freedom from deadlock.
See [O1 and O2](../current.md#total-triples-on-runs) for the
separate questions about composing total witnesses. The
[O1 loop rule](total-variant-loop.md) constructs a common tree from
uniform round bounds and tests both initial and feedback coverage.

## Reproduce

```sh
p=Silmaril.SSA.TotalRuns.Thms
make check CHECK_TARGETS="+$p +Silmaril.SSA.RunCong.Closed.Examples.Thms +Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/total-runs/Client.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 TotalRuns
lake env leanchecker --fresh "$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

The audit checks the six public and proof modules. The zero counts
ported source topics in this independent development.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/TotalRuns/Thms.lean
[closed]: ../../../../Silmaril/SSA/TotalRuns/Closed/Thms.lean
[cp]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Closed.lean
[client]: ../../../../tests/ssa/total-runs/Client.lean
[sys]: ../../../../Silmaril/SSA/Krishnaswami/Run/Sys/Defs.lean
[defs]: ../../../../Silmaril/SSA/TotalRuns/Steps/Defs.lean
[steps]: ../../../../Silmaril/SSA/TotalRuns/Steps/Thms.lean
[sp]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Steps.lean
