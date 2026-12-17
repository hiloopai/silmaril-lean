# S8 · A partial comparison requires fork serialization

**Even with both lock cancellations and all eleven exchanges, deleting a
dead scheduler entry can fail at a common partial type.** This holds for
regions and labels on an ordinary heap, including the empty heap. In the
full outer calculus a proof of this example must use `forkJoin` or
`forkFirst`. **Whether it has such a proof remains open here.**

[Neel Krishnaswami][notice] wrote *ssa-v2* and its calculi. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §6.1, `notes/lab-assertions-issues.md` issue 2
and `notes/concurrent/theorems.md` §6.1. He poses the multi-step case
as a question. The original threaded rules in `lean/SSA/Conc/{Embed,Rules,EqLaw}.lean`
give single-axiom lifting except pure uniformity. The label reduction
and the test through lock creation below are new Silmaril proofs.

## Exact scope

Use the standard `thr`, `specs`, `eff` and `ax` over infinite decidable
names. Full `LEqv` includes pure uniformity. The flag `true` requests
outer equations. [One total typing][total] suffices even for the inner
flag. With two partial typings, [intermediate typability][uniform] is
already known. The issue is derivability of the equations.

| [Public API][thms] in `Silmaril.SSA.RestrictiveExits.Partial` | Scope |
| --- | --- |
| `suspend_type`, `suspend_iff` | In unrestricted `CDer`, unit abstraction preserves the mode and grade of a region. Given two partial typings, it preserves and reflects their equation at either flag and every incoming label grade. |
| `region_iff_label`, `label_iff` | Unrestricted partial region S8, label S8 with identical promises, and `Uniform.LoopS8` are equivalent. For regions, `Uniform.heap_common_grade` even allows both premises to use `Fx.none`. |
| `separate`, `separate_lab` | Negative outer tests with all inner rules, and all outer schemas except the two that serialize a fork. The precondition need only admit one heap with empty tokens and no obligation. |
| `needs_fork` | Any selection deriving the region comparison on this input includes at least one of the two fork schemas. |

The [scheduler][inner] consults choice and jumps back to the same unit
entry. The second layout adds an unreachable entry. Pure uniformity
equates the layouts. The [client][client] gives both original partial
typings at `emp` and `Fx.none` and both partial label typings at the
same arrow. Applying a suspended label to unit and using arrow β
recovers the original region. The labels need no additional assumption
on the precondition or stoup.

## How the test survives lock cancellation

The [earlier test][exchanges] distinguishes recurrent scheduler events
on a singleton feedback carrier from those on a sum. It signals
immediately at every thread node, so creating and destroying a fresh
lock invalidates the test. The [new interpretation][proofs] generates
a fresh name at creation and continues unchanged at destruction.

* `Vault.add` stores the invariant as part of the frame while the
  caller owns the full token. `Vault.remove` can retrieve any whole
  lock, even out of creation order. Deposits can contain other tokens.
  `At.deposit` and `At.redeem` establish both changes of ownership.
* `preserved` proves agreement with the previous test whenever that
  test has no mark. Read-only code therefore retains its original
  resource witness, including for the read-only invariant rule.
* `rules` checks all typings and inner equations. `sound` checks the
  [selected outer calculus][selection], including contextual equations,
  transitivity and well-founded uniqueness. A fresh lock followed by
  destruction is invisible. Whole-lock acquire/release needs an
  obligation token, which these inputs and deposits never carry.
* Fork still signals immediately. This explains the two exclusions.
  No cancellation equation is assumed for a loop, and the test
  distinguishes proofs, without distinguishing the real executions.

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
