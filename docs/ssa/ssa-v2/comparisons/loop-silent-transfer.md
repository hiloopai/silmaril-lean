# Moving a terminating heap computation across a threaded loop

**Both loops admit autonomous divergence at exactly the same observer
states**, even when the conversion erases pointers or has several
outcomes. This holds on the designated standard SC heap under the
semantic round equation, partial label validity and a terminating
[private conversion][private]. The converted loop also adds no
infinitely marked runs. **Joining children in the
original round suffices for the full loop equation**, even with
[multiple returns and final heaps][multiple].
Both rounds can use thread operations and the set of names can grow.
If children stay live as names disappear, see [loss of fresh names
with live children][loss] for a rank test on the original round.

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/ghost.md`,
lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`, proposes these two
simulations in case (c). The language, standard heap, [order on
runs][orders] and [directional uniformity rules][unif] are his.
Recording, the extension to changing parts below and the client are
independent Silmaril proofs. See the [third-party references][papers].

## Which direction do I need?

Write `;` for stoup substitution. Let `t` and `u` be the original
and converted rounds, `e` their common exit and `h` the conversion.
`edge h` passes an exit through and runs `h` on feedback.
Compare the rounds `P = t ; edge h` and `Q = h ; u`, and the loops
`X = fix e t` and `Y = h ; fix e u`.

Use [`SSA.LoopConversion.SilentTransfer`][api]. Supply four
`CValidLab` judgments, `Labels.Private h` and [`Terminates J h`][defs].
For a total typing `v`, use `v.forget` and `terminates_of_total ph v`.
The original and converted invariants can use different parameter types.
Only admitted inputs are tested. Keep their actual tokens and obligations.

| Declaration | Round premise | Conclusion |
| --- | --- | --- |
| `silent` | None | `h ; ⊥ ≤ ⊥` at any exit type. |
| `forward` | `Q ≤ P` | `Y ≤ X` for arbitrarily many outcomes. |
| `divAt_iff` | `P ≃ Q` | `DivAt X r ↔ DivAt Y r` at each named, fitting observer and each specified state `r`. |
| `backward` | `P ≤ Q` | `X ≤ Y` with one outcome and any one of the three tests below. |
| `simulation` | `P ≃ Q` | `X ≃ Y` under the backward tests **or** with a local converted round, even with multiple outcomes. |

[`Labels.Ordered`][cuts] uses `Pool.LeRet`. The
equation uses `PoolOrders.SC.Std.poolEq`. They compare completed
pools, finite coverage, joint deadlock, autonomous divergence at an
observer state and infinitely many marked observer moves. The square
compares all admitted original inputs. It need not be derivable in a
syntactic equation calculus.

## Three ways to transfer marks from the original loop

`Labels.Single J h` fixes the pair of returned parameter and final
heap. Given convergence, it supplies uniqueness of this pair.
Choose **one** of the following.

1. `Retains J h`. On each conversion exit the names in the input
   parameter and heap occur in the environment, result or updated
   part, including its tokens. The rounds can leave live children.
2. `FeedbackWithin J t`. Check partial safety of one original
   round with a strengthened invariant on right returns. Their
   parameters and parts fit within the reservation at entry to
   the round. Children and observers can use more names. Left
   returns have no added restriction. The conversion can erase names.
3. `∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)`. On every
   branch, including child branches, join direct children before
   return or stop. Detaching does not discharge a join. This
   [structural test][joined] permits divergence and fresh names
   on every backedge. Use `joined_of_local` or `ForkFree.joined`
   when applicable. There is no join test on `u` or `e`.

The [multiple-outcome theorem][multiple] removes `Single` from test 3.
It also accepts arbitrarily long batches that drain at feedback.
For the [local receiver theorem][coverage], only `u.Local` is
needed in addition to the square and conversion hypotheses.
`forward_of_eq` and `divAt_iff_of_eq` allow a conversion equivalent
on runs to a private terminating one. `simulation_of_eq` also
accepts representatives of the two rounds. In each case check the
square on the actual programs.

## How a write history supplies the missing comparison

The [step proof][steps] classifies successful stable actions of the
standard machine. Only a write can change the heap. A free would
make the removed cell fit as a new frame, and allocation binds a
name. The [recording program][record] reads each old value just
before its write. It prepends an inverse write to a finitely
supported tree that ends by returning the original input. Thus
repeated stores to one address are undone in reverse order.

[Induction by absence of divergence][outcomes] lifts every possible
result and reflects every recorded result. No uniform bound on
the number of writes is needed. The [saved invariant][saved]
is the image of this computation, closed under permutations fixing
the environment. There is no need to encode the inverse program
in an SSA label type.

Write `a` for recording, `r` for restoration and `π` for projection
onto the converted result. The [run comparisons][compare] give
`a ; r ≃ id`, `a ; π ≃ h` and `π ≤ r ; h`. Reexecution can
choose the recorded outcome. Only `r ; h ≤ π` uses uniqueness.

The [loop argument][arrow] compares the converted round with
`r ; t ; edge a` using pure projection. Krishnaswami's
`LeRet.unif'` gives the converted-to-original order.
[Rolling feedback][factor] cancels each save and restore.
In reverse, the first two tests bound the support of the saved tree
by names available after projection. For the third, recording and
restoration add no children, so every auxiliary round is joined.
The [contact theorem][contact] then transfers a whole infinitely
marked run. The [earlier divergence theorem][div] already supplies
original-to-converted `DivAt` without any of these tests.

## What remains open?

- **Semantic silence alone.** `Private` requires a local label
  whose model actions are stable on every branch. `SilentAt` is
  an observation of the whole prefix followed by bottom. No proof
  here turns that observation into stable actions or a private
  representative. In particular, recording does not handle fresh
  allocation or deallocation inside the conversion.
- **Unrestricted reverse marks.** For a terminating private
  conversion, `feedback_iff_infs` identifies the only remaining
  test under the square. At any one fitting observer with live
  original feedback possible at every finite depth, must an
  infinitely marked original run have an infinitely marked
  converted counterpart? With one outcome, [failure][loss] would
  refute pure-map uniformity and force infinitely many stages
  introducing names the conversion erases. Separate runs for
  each finite prefix would not prove this inclusion.

These results establish semantic comparisons. They assert neither
syntactic admissibility nor a fairness or loop termination theorem.

## Check the fork and join example

The [client][client] uses an address and a thread ID as the original
key. The conversion discards the ID, writes zero at the address and
returns the address. On a singleton heap, the sole pointer to 1 and
the old ID 2 disappear. Each round forks and joins a fresh child.
The original round passes the child's ID on feedback and also writes
one and restores zero before the fork. The square uses the semantic
law for those two writes. Lean checks the square, the full equation,
failure of retention, non-purity and non-locality of both rounds.

Here is the same rule for an arbitrary threaded pair of rounds and
a store over a possibly unknown pointer. Save it as `Example.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref LoopConversion
open scoped ProdAlg

example {M : LTyR (thr ℕ).parts [] loc} (own : HasCell M)
    {t u : Label (A := ℕ) (.prod done loc) loc}
    (vt : CValidLab (.prod output M) t M)
    (vu : CValidLab (.prod output (holds 0)) u (holds 0))
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) output M (holds 0) t u (put 0))
    (joined : ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) output (.fix .stoup t) ((put 0).ssubst (.fix .stoup u)) M := by
  have v := put_owned 0 own
  have ph := put_private (A := ℕ) 0
  exact SilentTransfer.simulation (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret output)
    vt vu v.forget ph (SilentTransfer.terminates_of_total ph v) sq
    (.inr ⟨put_owned_single 0 own, .inr (.inr joined)⟩)

end SSA.Designated.SC.Std.PrivateStore
```

From the repository root run

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/SilentTransfer.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[orders]: ../krishnaswami-pool-orders.md
[papers]: ../papers.md
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Defs.lean
[private]: ../../../../Silmaril/SSA/LoopConversion/Labels/Defs.lean
[cuts]: loop-cuts.md
[coverage]: loop-heap-coverage.md
[div]: loop-divergence.md
[loss]: loop-loss-descent.md
[multiple]: loop-multiple-outcomes.md
[factor]: loop-factor.md
[unif]: ../../../../Silmaril/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR/Thms.lean
[joined]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Joined/Defs.lean
[contact]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Contact/Order/Thms.lean
[steps]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Steps.lean
[record]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Record.lean
[outcomes]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Outcomes.lean
[saved]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Save.lean
[compare]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Compare.lean
[arrow]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Arrow.lean
[client]: ../../../../tests/ssa/loop-conversion/SilentTransfer.lean
