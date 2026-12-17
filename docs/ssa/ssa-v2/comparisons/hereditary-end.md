# A hereditarily total thread cannot diverge after interaction

In [**Neel Krishnaswami**][notice]’s *ssa-v2*, a thread can be
[hereditarily total][closure] (T⇓) even if its code fails a threadwise
safety check. A proof can replace a prefix by an upper bound in the
order on runs, including inside the body of a thread.

**If every live thread has such a proof, no finite interaction
can lead to autonomous divergence.** The pool must fit beside a
named observer and each stop post must agree with the thread’s token.
If the program is closed and starts and returns with no lock
obligation, the standard SC scheduler also cannot block. Every
return satisfies the postcondition and preserves the caller’s frame.

## Which proof establishes what?

In `notes/concurrent/total-runs.md` §10.4, Krishnaswami gives the
argument for the closed program. Decision 76 at
`f8ab18d15403a6456758b9c69c5b62401c00c94d` chooses T⇓ for total
validity. Section 10.4.1 at `cceab225576adaa4a8a80ed5a6635d20e4a0c04d`
details corrections C1–C4. At
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef` he **proves the closed
theorem in Lean** as `SC.Pool.TotCl.run_tripleTotal`,
`Ref.scTotCl_run_tripleTotal` and `SC.Std.scTotCl_run_tripleTotal_std`.
Section 10.4.2 at that revision still asks for the moving-observer
result used in §10.5.

This page describes independent Silmaril proofs of both results
through one induction. We use Krishnaswami’s [definitions][closure],
[order on runs][order], [total step analysis][step] and
[closed scheduler correspondence][sched]. The [internal step proof][take]
extends his case analysis in `PoolTotDiv` at
`3a3081d7765744e3923f6407a11dfff9a05bec73`. The
[exit calculation][region] follows his designated `Conc/Closed`
proof. See the [third-party references][papers]. These results leave
all earlier typing judgements unchanged.

## Use the public theorems

Import [`Silmaril.SSA.TotalRuns.Hereditary.Thms`][api]. The namespace
is `SSA.TotalRuns.Hereditary`. The machine hypotheses are W1 for
the world, persistent actions, equivariance, no invention of names
and permutation stability of formula semantics. I0 means that no
base action is defined with an empty set of outcomes.

| Theorem | What to supply | Guarantee |
| --- | --- | --- |
| `standard` | Hereditary region validity and admission of each owned heap | Framed total scheduler triple on the designated SC heap |
| `closed_region` | Same, with W1, equivariance, no invention, local base actions and I0 | Same guarantee on a designated model |
| `total_triple` | Machine hypotheses, I0, supported post, hereditary tree at each owned world | Same guarantee for trees |
| `partial_triple` | W1, equivariance, no invention, supported post and run validity at each owned world | Framed partial scheduler triple |
| `not_stuckAt` | Machine hypotheses, I0, still frame, nil table, no held cells or root stop, return with no lock obligation | No reachable dead state with a live thread |
| `not_divAt` | Machine hypotheses, hereditary stage, named fitting start, eligible stop post | No autonomous divergence at any observer endpoint |
| `pool_not_divAt` | Machine hypotheses, known fitting pool and [a hereditary proof per live thread][defs] | Same guarantee for any number of initial threads |
| `not_le_bot`, `ends_of_ro` | Machine hypotheses, hereditary tree without root stop, existence of a fitting start | Bottom cannot be an upper bound. A read-only bound gives a return bound. |
| `ro_inv` | Designated model hypotheses, hereditary read-only region, fitting starts and lockset-insensitive exits | Preserve an invariant and add a separating frame |
| `sound` | Machine hypotheses, known fitting pool and [run validity at each live thread][defs] | Every reachable pool fits and has no local fault |

The closed tree starts on `(w, emp)` at ceiling `⊤`, lockset `∅`,
with `retPost True Q` and the empty stop post. Its reservation may
depend on `w`. Unlike the tree hypothesis in §10.4.2, it need not
contain the support of `w`. The proof adds the necessary names at
the scheduler start. The closed region has empty context, no holes
and an arrow exit. Entry has the obligation `obs ⊤ ∅`. At exit
separate this obligation from the result assertion. `standard`
discharges every machine hypothesis. No scheduler fairness or
assumption about soundness of a derivation is needed.

`total_triple`, `closed_region` and `not_stuckAt` require I0 from the
caller. `pool_not_divAt` allows an observer that owns locks, resumes
threads or moves infinitely often. It rules out a thread at bottom
and an infinite internal run after any finite prefix. It does not
bound the number of internal steps interspersed with
infinitely many external moves or exclude open deadlock. See
[finite work][finite] for the threadwise semantics. We make no
claim here about release/acquire adequacy.

## The pool invariant

1. [Split off one live thread][union] beside an observer containing
   the others. Reverse the split, leaving the table and outbox with
   the remaining threads. Induct on their number. Each reading
   accounts for any first local fault, so both sides of a prefix
   replacement have the soundness needed for the order on pools.
2. [Track each live thread][layer] with an ordinal, its own reservation
   and a post at stop compatible with its token. In the closed proof,
   running table entries have live owners at the right level. Held
   cells have distinct levels in their owner’s lockset. The frame,
   rest, outbox, free locks and stopped entries contain none (C2).
3. [Replace a prefix][replace] before stepping if the thread cannot
   expose a total step. Extend the reservation by union with the
   witness names. The initial pool and observer stay fixed. Fresh
   names on the run can change. Only the **existence** of a bad
   observer endpoint must survive enlargement (C1).
4. [Induct on the multiset][descent] of live ordinals. A replacement
   or internal step decreases it, including a fork into two smaller
   stages. Observer moves preserve ranks, so at fixed ranks induct
   on the finite path to the bad state. In the closed case every
   [wait][progress] has a live owner at a strictly lower level (C3).
   Removing the frame and then the outbox part from the [final
   product][exits] gives the required scheduler post (C4).

## Read-only strengthening

A read-only comparison gives two alternatives. Refinement of bottom
would force autonomous divergence at a fitting start. Ruling it out
leaves a return bound. By [`LeRet.ret_unique` and `supp_ret`][step],
the value is unique and supported in the original reservation.
This step places no restriction on exit assertions. Applying
Krishnaswami’s read-only strengthening theorem in `ro_inv` requires an
exit assertion insensitive to the lockset. Both the invariant and
the separating frame may inspect that lockset.
Supply `HasStart` once per physical part. A start for the empty
reservation already gives one for every finite reservation by
`Pool.HasStart.any`. For inputs without a fitting start, see the
[standard-heap counterexample and conditional total rule](no-start-ro.md).

Save this client as `Example.lean`. It uses the [effect on runs][eff]
on the standard SC heap to discharge the pointwise read-only premise.
Only the `.ro` component of this version of `CEffRegR` is used.
The library theorem takes `RoR` directly and does not depend on a
choice of effect flag for equations.

```lean
module

import Silmaril.SSA.TotalRuns.Hereditary.Thms

namespace SSA.Designated.Ref

open SSA.Ref SSA.Designated.SC.Std
open scoped ProdAlg

theorem strengthenHereditary {A : Type} [DecidableEq A] [Infinite A]
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr A).parts Γ l} {r : CTm (thr A) Γ ξ l .reg}
    {P J F : CAssn (thr A) Γ} {δ : Fx}
    (indep : ∀ γ x, NoLockset (L.at γ x))
    (st : ∀ γ q, q ∈ P.sat γ → Pool.HasStart (model A).sig ((model A).lab l) (thr A).sem ∅ q.1)
    (valid : (scTotCl (thr A)).ValidReg L r P)
    (effect : V4b3f8f5b.SC.CEffRegR L r P δ) (ro : δ.ro) (φ : Fx) :
    (scTotCl (thr A)).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  TotalRuns.Hereditary.ro_inv Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16
    SSA.Std.localActD16 indep st valid (fun γ q h D names part => (effect .ro ro γ q h D names part).2) φ

end SSA.Designated.Ref
```

## Check the initialized program

In the [named client][client] Krishnaswami’s [N6][n6] forks and joins
with one owned zero cell. `hereditary` uses a replacement at an
enlarged reservation. `outside` rules out every threadwise partial
post. `scheduler` applies the new total theorem. `initialized`
checks the unique actual scheduler outcome at address zero. `twice`
and `noAutonomousTail` compose two executions at T⇓ and exclude
divergence at every named observer endpoint. `parallel` starts with
any number of live copies at their own cells.

`moving` constructs a named observer with one bit. It can keep
flipping the bit and marking moves beside two sequential copies
of N6 at address zero. The initialized pool admits infinitely
many marks (`Inf`) and has no autonomous tail (`DivAt`) at
either value of the bit.

```sh
m=Silmaril.SSA.TotalRuns.Hereditary.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiTotalClosures.Thms \
  +Silmaril.SSA.RunCong.Closed.Examples.Thms +Silmaril.SSA.TotalRuns.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/total-closures/Hereditary.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[papers]: ../papers.md
[closure]: ../krishnaswami-total-closures.md
[order]: ../krishnaswami-pool-orders.md
[step]: krishnaswami-pool-total.md
[sched]: krishnaswami-closed-runs.md
[finite]: total-runs.md
[n6]: natural-order.md
[eff]: ../krishnaswami-det-runs.md
[api]: ../../../../Silmaril/SSA/TotalRuns/Hereditary/Thms.lean
[defs]: ../../../../Silmaril/SSA/TotalRuns/Hereditary/Defs.lean
[take]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Step.lean
[region]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Region.lean
[union]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Union.lean
[layer]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Layer.lean
[replace]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Replace.lean
[descent]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Descent.lean
[progress]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Progress.lean
[exits]: ../../../../Silmaril/Proofs/SSA/TotalRuns/Hereditary/Scheduler.lean
[client]: ../../../../tests/ssa/total-closures/Hereditary.lean
