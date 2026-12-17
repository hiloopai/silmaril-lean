# S8 · Removing a dead entry needs two kinds of fork law

**No single outer law suffices to remove a dead entry from a partially
typed scheduler on the standard heap.** For both regions and labels,
a derivation of this example requires at least one law from each row.

| Required in the selection | What it does |
| --- | --- |
| `forkJoin` or `forkFirst` | Serializes a child into the parent. |
| `forkFork` or `forkPast` | Moves a fork across another fork or a local computation. |

The other eleven outer laws and every inner rule can be present in
either case. **Whether the two kinds of law together suffice remains
open.** This is a question about derivations. The two real schedulers
have [literally equal original trees](original-trees.md), even as children of a fork.
Any separator for the full calculus [must detect a fresh join](pending-joins.md).

[Neel Krishnaswami][notice] wrote *ssa-v2* and its calculi. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §6.1, `notes/lab-assertions-issues.md` issue 2
and `notes/concurrent/theorems.md` §6.1. He poses the multi-step case
as a question. The original threaded rules in `lean/SSA/Conc/{Embed,Rules,EqLaw}.lean`
give single-axiom lifting except pure uniformity. The label reduction
and the two tests below are new Silmaril proofs.

## Exact scope

Use the standard `thr`, `specs`, `eff` and `ax` over infinite decidable
names. Full `LEqv` includes pure uniformity. The flag `true` requests
outer equations. [One total typing][total] suffices even for the inner
flag. [Two read-only partial typings](read-only-exits.md) also suffice,
even with divergence. For arbitrary partial typings, [intermediate typability][uniform] is
already known. The [divergence reduction](divergent-exits.md) restricts
each equation exactly to inputs where both programs may diverge.

| [Public API][thms] in `Silmaril.SSA.RestrictiveExits.Partial` | Scope |
| --- | --- |
| `suspend_type`, `suspend_iff` | In unrestricted `CDer`, unit abstraction preserves the mode and grade of a region. Given two partial typings, it preserves and reflects their equation at either flag and every incoming label grade. |
| `region_iff_label`, `label_iff` | Unrestricted partial region S8, label S8 with identical promises, and `Uniform.LoopS8` are equivalent. For regions, `Uniform.heap_common_grade` even allows both premises to use `Fx.none`. |
| `separate`, `separate_lab` | Negative outer tests with all inner rules, and all outer schemas except the two that serialize a fork. The precondition need only admit one heap with empty tokens and no obligation. |
| `serial_separate`, `serial_separate_lab` | With both serializations and both lock cancellations, omit only `forkFork` and `forkPast`. |
| `needs_both`, `label_needs_both` | Both necessary conditions above. The precondition must admit one heap with empty tokens and **any** obligation. The label grade is arbitrary. `needs_fork` specializes the first condition. |
| `spawnTwo`, `exchange_children` | Exchanging two non-returning children gives a full-calculus equation outside the second selection. |

The [scheduler][inner] consults choice and jumps back to the same unit
entry. The second layout adds an unreachable entry. Pure uniformity
equates the layouts. The [client][client] gives both original partial
typings at `emp` and `Fx.none` and both partial label typings at the
same arrow. Applying a suspended label to unit and using arrow β
recovers the original region. The labels need no additional assumption
on the precondition or stoup.

## Two tests on the same syntax

The [earlier test][exchanges] distinguishes recurrent scheduler events
on a singleton feedback carrier from those on a sum. It signals
immediately at every thread node, so creating and destroying a fresh
lock invalidates the test. The [new proofs][proofs] retain the same
feedback but give a common interpretation to all the lock operations.

* `Reserve` stores each free lock’s invariant, a private cell with
  each lock’s held bit, and each completed child’s postcondition.
  Only the test heap contains the extra cells. Deposits can contain
  tokens and can be withdrawn in any order. `Accounted.flip` updates
  the held bit using a possibly fractional share. Trying a held lock
  signals. Two acquisitions commute and whole-lock cancellation
  restores both the bit and the invariant.
* `preserved` proves agreement wherever the earlier test has no
  mark. In particular, read-only code retains its resource witness.
  `rules` validates every original typing and inner equation. `sound`
  handles the [selected outer calculus][selection], including
  transitivity, congruence under loops and well-founded uniqueness.
* The first test signals immediately at a fork. This validates all
  eleven exchanges. The second runs the child first. `child` and
  `parent` switch obligation tokens while preserving the physical
  frame. Joining redeems the child’s deposit. Both serialization
  laws now hold because unused fresh handle names can be hidden.

The second test **cannot** model arbitrary exchange. In
`exchange_children` each child runs one of the two schedulers with
no possible return. The eager test therefore sees only the first
child’s mark. The real `forkFork` equation exchanges them at `emp`
with no other outer law. This proves strictness for a threaded
equation, without settling the comparison of the two real layouts.

The [base fix-ignores derivation][reset] concerns M9 and uses
`Ref.Der.fixSim`. It answers a different question about a reset on a
back edge. S8 here uses the threaded `CDer` at the cited revision,
which has no such inference. No removal or cut typing premise occurs
in the results above.

## Reproduce

```sh
t=Silmaril.SSA.RestrictiveExits.Partial.Thms
lake build --wfail "+$t"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/PartialOuter.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[thms]: ../../../../Silmaril/SSA/RestrictiveExits/Partial/Thms.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/Partial
[selection]: ../../../../Silmaril/SSA/RestrictiveExits/Outer/Defs.lean
[client]: ../../../../tests/ssa/PartialOuter.lean
[inner]: ../../guides/ssa-heap-cycles.md
[total]: ../../guides/ssa-heap-total.md
[uniform]: ../../guides/ssa-uniform-exits.md
[exchanges]: ../../guides/ssa-heap-exchanges.md
[reset]: reset-simulation.md
