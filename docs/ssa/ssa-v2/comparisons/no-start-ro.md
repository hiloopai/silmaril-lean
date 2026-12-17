# Total read-only framing can fail at an input with no fitting start

**[Neel Krishnaswami][notice]** asks in *ssa-v2* whether the
sequentially consistent (SC) heap validates total `roInv` when the
exit ignores the lockset but the entry need not admit a fitting pool.
**It does not.** The [counterexample][example] has a threadwise total
premise, the full unit effect on runs and a lockset-free invariant.
The strengthened contract has **no hereditarily total implementation**.

These are independent Silmaril proofs for `notes/concurrent/total-runs.md`
§10.5 and `notes/concurrent/invariant-safety.md` §7.12, decision 78
at `cca8a962e129308e1466db1fc2d63aa56455f8c2`. They concern the
[unguarded total relations][closure]. The [partial rule][rule] of
decision 74 and the meaning of totality are unchanged. See the
[third-party references][papers].

The [guarded interpretation at `5f8fd950` and inference at
`99f14096`](../krishnaswami-started-total.md#independent-comparisons-and-clients)
validate this same strengthened contract.

## One region, two admitted inputs

Import [`Silmaril.SSA.NoStartRO.Thms`][api]. In
`SSA.NoStartRO.Example`, the [program][defs] takes a lock name
`a` and a tag. Both formulas prescribe whole **unheld** locks.
The inner lock protects the empty part. The outer lock protects the
inner lock at **the same name**. There is no recursive formula.

| Tag | Required at entry | Program | Fitting pool | Original exit |
| --- | --- | --- | --- | --- |
| Left | Outer lock | Destroy `a`, return unit | Impossible | Inner lock |
| Right | Inner lock | Return unit | Exists | Inner lock |

The [start test][starts] for a whole free lock requires its invariant
to compose with the **whole** input. At the left tag that would
combine two different whole cells at `a`. The [threadwise destroy
clause][step] removes the old cell **before** adding the invariant.
It therefore has a compatible outcome. The program itself is
threadwise total on both inputs (`thread_total`).

At the left tag there are no fitting pools over which to test the
order on runs. The supported destroy tree is below a unit return
there. At the right tag the tree is that return. Hence `effect`
proves every predicate and exit test of `CEffRegR … Fx.one`.
The read-only assertion is about **runs**. It does not say that
destroy is a read-only primitive.

Take the invariant to be the entry assertion and the separate frame
to be empty. At the left tag the strengthened exit requires the
same part to be both the outer and the inner cell. At the right tag
it still accepts the original return. Both entries carry `Obs.none`,
which allows every ceiling and lockset. The earlier
[missing-level counterexample][levels] involved a held lock. Here
`compatible` proves the held-lock condition for **every** lockset.

| Question | Public declaration in `SSA.NoStartRO.Example` |
| --- | --- |
| Are the resources and premises inhabited? | `mem_left`, `mem_right`, `protected_part`, `no_start`, `fits`, `pre_free`, `out_free` |
| What survives strengthening? | `partial_valid` on both branches and `right_total` at a fitting entry |
| Could another tree meet the missing exit? | `post_empty`, `no_tree` for arbitrary reservations and locksets at ceiling zero, `invalid` for any region in this context |
| Which total inferences fail? | `counterexample` at pointwise T↓ and hereditary T⇓ |

The [judgement client][judgments] checks the original and both
strengthened modes in the earlier `Vff77e904.Ref.CJudg.Sem`, where
total safety is threadwise. It also refutes the older `RoInvAtR`
clause with hereditary safety substituted for threadwise safety.

The premise is a **semantic judgement**. There is no claim of a
derivation of the unit effect for destruction, of an unsound
published rule, or of a bad scheduler run from a fitting input.

## Why an empty exit excludes every witness here

An empty post alone is insufficient. If the whole free lock has
**no** invariant witness compatible even with the remainder, destroy
has no continuation obligation. `impossible_destroy` proves that
every supported tree at that part has both closures with **any**
return post. This includes the candidate empty invariant in §10.5.

For the two nested locks the [exit theorem][exit] applies instead.
[`Reserved`][reserve] means that a compatible frame contains
deposits for the whole free locks in the combined part. A deposit
may be reached by one exchange for a free cell at the same name.
The outer lock reserves the empty part via the inner lock.

When no formula level passes the `Below` test, the parent cannot
acquire or join. No held cell is present to release. The
[induction][induction] takes a base outcome with the deposits as a
frame, follows the parent at fork, reserves the invariant at newlock
and recovers a compatible part at destroy. It preserves the
lockset. Hereditary prefix replacement keeps these premises and
both posts. Thus the return or stop post is inhabited at some
larger reservation. Region validity excludes stop. Applying this
argument at ceiling zero rules out every witness, even after
reserving more names. It proves post inhabitation without
constructing an execution of the impossible input.

## The missing return condition

The [positive laws][positive] use Krishnaswami's fitting-start
argument and the [nondivergence theorem][ends]. Suppose the region
is hereditarily valid and read-only on runs, the exit ignores the
lockset and the machine satisfies W1, equivariance, no invention
of names and locality of base actions.

* `AdmitsReturn L P J` asks only at holdings in **both** `P` and
  invariant `J` that admit no start. Some result must accept the
  unchanged holding in `L`. It may use additional names.
* `strengthen_below` produces a total upper tree for each framed
  holding. `strengthen` gives hereditary validity. The invariant and
  frame may inspect the lockset. No start is required for their join.
* `strengthen_iff` makes the test necessary and sufficient for
  validity with every frame when `J` determines the holding at a
  fixed token and each such impossible input has reserved deposits
  and admits a level test disabling all waits. Necessity uses only
  the empty frame. Without these hypotheses the test is sufficient.

The [named client][client] proves `leftTest` for arbitrary exits of
the actual region. `repaired` accepts the outer cell as an additional
exit, keeps both inputs and obtains the strengthened judgement for
**every** frame. `emptyFormula` checks the contrasting empty
invariant on the standard heap.

## Reproduce

Save the following as `ReadOnly.lean`.

```lean
module
import Silmaril.SSA.NoStartRO.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC.Std SSA.NoStartRO.Example
open scoped ProdAlg

theorem framingFails :
    (scTot (thr ℕ)).ValidReg out program pre ∧
    (scRuns (thr ℕ)).ValidReg strengthened program inputs ∧
    ¬ (SSA.Ref.scTotCl (thr ℕ)).ValidReg strengthened program inputs :=
  ⟨thread_total, partial_valid, invalid program⟩

#print axioms SSA.NoStartRO.Example.counterexample
#print axioms SSA.NoStartRO.strengthen_iff
```

```sh
m=Silmaril.SSA.NoStartRO.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiPartialRo.Std.Corollaries.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/no-start-ro/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/no-start-ro/Judgments.lean
lake env lean -DautoImplicit=false -DwarningAsError=true ReadOnly.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[papers]: ../papers.md
[rule]: krishnaswami-partial-ro.md
[closure]: ../krishnaswami-total-closures.md
[levels]: total-closure-bounds.md
[ends]: hereditary-end.md
[api]: ../../../../Silmaril/SSA/NoStartRO/Thms.lean
[example]: ../../../../Silmaril/SSA/NoStartRO/Example/Thms.lean
[defs]: ../../../../Silmaril/SSA/NoStartRO/Example/Defs.lean
[starts]: ../../../../Silmaril/SSA/RunEffectStarts/Pool/Thms.lean
[step]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/PartsTot/Defs.lean
[reserve]: ../../../../Silmaril/SSA/NoStartRO/Defs.lean
[exit]: ../../../../Silmaril/SSA/NoStartRO/Exit/Thms.lean
[induction]: ../../../../Silmaril/Proofs/SSA/NoStartRO/Step.lean
[positive]: ../../../../Silmaril/SSA/NoStartRO/Rule/Thms.lean
[client]: ../../../../tests/ssa/no-start-ro/Client.lean
[judgments]: ../../../../tests/ssa/no-start-ro/Judgments.lean
