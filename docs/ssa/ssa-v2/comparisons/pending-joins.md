# S8 · A separating test must see a fresh join

**A test that distinguishes the two scheduler layouts and respects every
outer equation must distinguish waiting for the child from running the
parent immediately.** This holds in at least one orientation of the very
same pair. A second constraint comes from the heap. Either thread can
free a cell while the other tries to inhale it. After the join, both
programs are provably equal to a single free, even beside a frame.

These are independent Silmaril derivations in [Neel Krishnaswami’s
*ssa-v2*][notice]. They leave **partial outer S8 open**. The claim in
question is that full unrefined λ_lab equality of two terms, together
with partial typings at the same refined interface, implies an equation
in the threaded calculus. Use `Std.thr`, `specs`, `eff` and `ax` over
infinite names with decidable equality, and the outer flag `true`.
Krishnaswami poses the lifting question in `notes/concurrent/theorems.md`
§6.1 and `notes/lab-assertions-issues.md`, issue 2, at
`80df7eaef18731316a51ccf036a32b6eb662b033`. His
`lean/SSA/Conc/{Embed,Rules,EqLaw}.lean` and `lean/SSA/Std/AxAgree.lean`
supply the embedding, rules and laws used here.

## Why the join matters

[Full equality gives identical original trees](original-trees.md).
[One total typing](../../guides/ssa-heap-total.md) or
[two read-only typings](read-only-exits.md) suffice for syntactic
lifting. With arbitrary partial typings, deleting a dead entry from
the scheduler loop [fails for the inner flag](../../guides/ssa-heap-cycles.md).
[Two earlier tests](partial-outer.md) cover selections of outer laws.
One signals at a fork and the other runs the child first. If the
precondition admits a heap with empty tokens and any one obligation,
a derivation for this pair requires both fork motion and fork
serialization. At the impossible precondition, `eqBot` needs neither.

Here `r` and `s` are arbitrary threaded regions with no ordinary exits
and partial typings from `emp`. They can contain ghost and thread
operations. `parallel r s` forks `r` with empty transfer and promise,
then runs `s` with the handle unused. `joined r s` joins that handle
before entering `s`. In the following calculation `≃` denotes an
actual outer `CDer` equation at any frame.

```text
joined r s ≃ r                joined s r ≃ s
parallel r s ≃ parallel s r
```

For the first line, `forkJoin` serializes the child. Its empty exit
has a unique adapter by top η, so stoup β eliminates the continuation.
For the second line, introduce two children, join the inner one first,
then join the outer one and loop. Serializing the inner fork absorbs
the second join and the loop. Alternatively, exchange the two forks,
swap the handle variables, exchange the joins, then contract the new
inner fork. This proves exchange of a **single** child and parent.
The same fork exchange and two applications of commutativity give
associativity. The joins in this derivation have real handle resources.

If both immediate joins were invisible to a sound test, the displayed
equations would give identical observations of `r` and `s`.
`detects_join` requires neither a compositional test nor an interpretation
of a heap. `invisible_join` gives the consequence for tests whose fork
respects equality of parent observations. These results neither supply
a separating test nor assert that a join can be erased.

## A blocked inhale can become enabled

Start with `l ↦ − ∗ F`. The two choices in `Cell.handoff` are as follows.
The promise returned by the child is empty in both cases.

| Who frees the original cell | Child receives | Child runs | Parent runs before joining |
| --- | --- | --- | --- |
| `.parent` | Empty part | Inhale the cell, then free it | Free the cell |
| `.child` | The cell | Free the cell | Inhale the cell, then free it |

In the first row, `forkPast` moves the locally and totally typed free
before the fork, then `forkJoin` serializes the child. In the second
row, `forkFirst` uses the child’s local total typing, with the empty
obligation at level zero on both entry and return. Neither proof
requires totality of the inhale. Both yield free, inhale, free in
sequence. By `freeExhale` the first two actions form havoc, and
`havocFree` leaves one free. Framing gives the same exit promise
for every `F`.

The standard machine returns `some ∅` for the inhale exactly when
the address belongs to the current heap domain. This is blocking.
A fault would be `none`. For an absent cell, the proof uses Krishnaswami’s
compatibility theorem in `lean/SSA/Ghost/Total.lean` with a numeric
singleton heap. The [client][client] frees cell 0 while cell 1 still
points to 0. The inhale has no outcomes before the free and has
outcomes afterwards. This is a step calculation on the shared heap.
It makes no scheduling or eventual progress claim.

Allocate a fresh cell initialized to zero, run either protocol, then
continue with a partially typed region. Congruence and `allocFree`
cancel this entire prefix. Consequently, comparing the two prefixed
scheduler layouts is **equivalent** to comparing their suspended
labels at the original input and any incoming grade. This explains
why a test cannot permanently discard the continuation on the strength
of the initial block. The equation between the layouts still needs
a proof or a countermodel validating all the outer laws.

## Public API and checks

Import [`Silmaril.SSA.PendingJoins.Thms`][header]. The [syntax][defs]
and theorems share the namespace `Silmaril.SSA.PendingJoins`.

| Declarations | Use |
| --- | --- |
| `fromEmpty`, `FromEmpty.frame`, `parallel_type`, `joined_type` | Construct partial typings. `FromEmpty` forgets the effect guarantee. |
| `joined_eq`, `parallel_comm`, `parallel_assoc`, `parallel_cong_right` | Derive outer equations. For `joined_eq` only the child must type from `emp`. |
| `detects_join`, `invisible_join` | Apply the necessary condition on observations. |
| `Cell.handoff_type`, `Cell.handoff_eq`, `Cell.blocked_iff` | Type and simplify both protocols and decide when the inhale has no outcomes. |
| `Cell.withCell_type`, `Cell.cancel`, `Cell.cancel_iff` | Preserve arbitrary exits and preconditions. The prefixed typing uses `Fx.none`. Each continuation may have its own grade. |

The [named clients][client] include `guardedLabel`, `admitted`, `release`,
`unblocks` and `returning`. They use public headers only. The
[proofs][proofs] derive the equations in the original rule system.

```sh
t=Silmaril.SSA.PendingJoins.Thms
u=Silmaril.SSA.RestrictiveExits
lake build --wfail "+$t" "+$u.Partial.Thms" "+$u.Trees.Thms"
d=.lake/build/lib/lean/tests/ssa
mkdir -p "$d"
for c in PendingJoins PartialOuter OriginalTrees; do
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$d/$c.olean" "tests/ssa/$c.lean"
done
lake env leanchecker --fresh tests.ssa.PendingJoins
make check CHECK_TARGETS="+$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[header]: ../../../../Silmaril/SSA/PendingJoins/Thms.lean
[defs]: ../../../../Silmaril/SSA/PendingJoins/Defs.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/PendingJoins
[client]: ../../../../tests/ssa/PendingJoins.lean
