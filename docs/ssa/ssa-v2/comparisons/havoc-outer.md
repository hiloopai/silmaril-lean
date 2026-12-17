# Which thread laws are needed to move allocation past havoc?

With **two incoming cells** in the precise part, the original outer
heap calculus can prove both exchange and absorption when the entry
size is bounded. In either proof the available laws must include
**at least one from each row**.

| Kind of fork law | Alternatives |
| --- | --- |
| Cancellation | `forkJoin` or `forkFirst` |
| Motion | `forkFork` or `forkPast` |

This necessity holds as soon as **one** input without thread or lock
tokens admits a reset part of size at least two, even for predicates
with no upper bound. All lock laws, including both cancellations, can
remain available. The table gives necessary conditions. It does not
say that every pair suffices.

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, gives these two havoc
rules in `notes/concurrent/equations.md` §4.8 and the fork laws in
§4.12. [L1](havoc-allocation.md#what-the-pin-asserts) concerns
semantic validity. The [calculus][law] delegates the two havoc rules
to the signature. The original [standard heap table][table] gives
twelve other axioms. The necessity and cutoff results are new
Silmaril proofs about derivability with that table.

## Apply the test

Let `H` exhale and then inhale a precise heap predicate `Q`.
Let `A` allocate a cell containing `w` and bind its private address
`x`. Use `Q.wk` below the binder. Every test returns `x`.

| Placement | Equation |
| --- | --- |
| `.before` (exchange) | H A return x = A H return x |
| `.both` (absorption) | H A H return x = A H return x |

[Outer.Der][outer] takes a predicate on law tags after the usual
`Std.specs`, `Std.eff` and `Std.ax`. It keeps **all** original
typings and inner equations. `Outer.all_iff` recovers the original
`CDer` when all tags are allowed.

In [SSA.HavocOuter][api], use **`needs_forks`** for an arbitrary
selection. Supply the alleged outer derivation and one admitted
input part with empty tokens. Exhibit a split of its heap into a
`Q`-heap of at least two cells and any other heap. Determinacy of
the unit family of `Q` at that environment suffices. The input's
obligations and the return contract are arbitrary.

For an exact criterion, let the selection be contained in
[`Partial.withoutForkCancellation` or `Partial.withoutForkMotion`][sel].
Assume determinacy at every environment. Let `P` entail `Q`.
Each of the following judgments holds **iff every heap in `P` has at
most one cell**. There is no size bound on the refill from `Q`.

* **`response_iff`** starts with `liftA P` and returns the fresh
  address with `Q ∗ (x ↦ w)`.
* **`private_iff`** uses the same input and contract. Both terms
  expand allocation under a common `new x`. The
  [open-body test](havoc-allocation.md#why-the-binder-matters)
  has a different cutoff.
* **`suffix_iff`** quantifies over *every* concurrent remainder `F`
  and *every* suffix partially typed at the split postcondition
  with `F`. The negative direction takes the address return and
  empty remainder. A given suffix could hide the difference.
  Split typing adds a premise to §4.1's endpoint convention.

## A chain of two cells

The [clients][client] use a chain starting at the only parameter.
For example, the root points to a second cell whose contents are
zero. Allocation also stores zero. A refill can have any positive
length. `two_cells` proves the equation at entry bound two in the
full outer table and refutes it in each of the two selections.
`necessary` tests a caller's choice of tags. `one_cell`,
`framed_exchange` and `unbounded_past` exercise the three criteria.
The [inner clients][inner] check endpoint typings and semantic
agreement on the same chain.

## Why two tests are needed

The [depth invariant](havoc-depth.md#why-the-test-works) counts
transfers at the returned address. A bulk exhale before allocation
leaves its zero counter unchanged. The same exhale after allocation
uses up its increment. Matching the final address and heap forces
the same last refill. The intermediate refill in absorption cancels.
The counters are only for testing proofs.

The [outer proof][proof] uses the existing
[reserve for locks and handles][reserve]. A lock has a hidden held
bit. A free lock deposits its invariant and a completed child
deposits its postcondition. Lock operations keep the counters
unchanged. The two tests differ at a fork.

* **Without cancellation**, signal immediately. Swapping two forks
  preserves the signal. In `forkPast` the local prefix is totally
  typed, so the test has an answer even when run before the signal.
* **Without motion**, run the child first and pass its final counters
  to the parent. With immediate join this gives the sequential result.
  The same calculation validates `forkFirst`, even with a parent
  computation before the join.

All three tests share the [same rule induction][rules]. For
read-only invariant restoration, the test that signals at all
thread operations has a quiet answer. Both new tests preserve
that answer with the same reserved resources. The proof also
handles recursive labels, effect transfer and congruence in
arbitrary intermediate syntax.

## Remaining full-table question

[Bounded derivations](havoc-derivations.md#using-the-laws-of-threads)
use both cancellation and motion. Every fixed finite bound works.
The two tests above each omit a pair, so neither refutes a single
full-table derivation on unbounded inputs. Such a derivation or
refutation remains open. See [the limit of a single equality
interpretation](havoc-allocation.md#limits-of-a-countermodel).
Changing writes and scheduler choice are separate questions.
[Free absorption](havoc-derivations.md#free-absorption-is-independent)
already has a full-table counterexample.

## Reproduce

```lean
module
import Silmaril.SSA.RestrictiveExits.HavocOuter.Thms

#check SSA.HavocOuter.needs_forks
#check SSA.HavocOuter.response_iff
#check SSA.HavocOuter.private_iff
#check SSA.HavocOuter.suffix_iff
```

```sh
t=Silmaril.SSA.RestrictiveExits.HavocOuter.Thms
make check CHECK_TARGETS="+$t +Silmaril.SSA.HavocAllocation.Tests +Silmaril.SSA.RestrictiveExits.Partial.Thms"
for f in HavocDepth HavocOuter; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/$f.lean"
done
lake env leanchecker --fresh "$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[law]: ../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean
[table]: ../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[api]: ../../../../Silmaril/SSA/RestrictiveExits/HavocOuter/Thms.lean
[outer]: ../../../../Silmaril/SSA/RestrictiveExits/Outer/Thms.lean
[sel]: ../../../../Silmaril/SSA/RestrictiveExits/Partial/Defs.lean
[client]: ../../../../tests/ssa/HavocOuter.lean
[inner]: ../../../../tests/ssa/HavocDepth.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/HavocOuter/Rules.lean
[reserve]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/Partial/Reserve.lean
[rules]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/HavocDepth/Rules.lean
