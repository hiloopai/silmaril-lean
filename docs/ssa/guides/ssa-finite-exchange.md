# When primitive exchange extends to sequential SSA regions

**Neel Krishnaswami** wrote *ssa-v2*, including the λ_lab rules and nominal run semantics.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The comparison, proofs and clients here
are new. They use the pinned calculus unchanged.

**Result.** Suppose the two prefixes maintain separate ownership and the independent
primitive rule applies at every pair of actions exposed by their interleavings.
Then M8 holds if **both** prefixes are total or **both** branch finitely in every
frame. The common continuation can have unbounded choice or divergence.
Choosing a different restriction for each prefix fails. Checking only the declared
grades of the pinned Lean typings also fails, even when both restrictions hold.

## Which claim is being tested?

| Pinned text | Conditions and conclusion |
| --- | --- |
| `notes/lab-assertions.md` §§1.5, 3.6 | Independent effects contain no ghost operations. Every action on one side is independent of every action on the other. A jump receives the label's substituted effect. |
| Same note §§4.7, 5.1, (I3) | For independent primitive kinds and arguments fixed before either action, the precondition must entail the two specification preconditions on separate parts, with arbitrary remainder. The returned values keep their positions in the continuation. |
| Same note §4.10, (M8) | Two separately typed single-exit regions with identity exit effects and independent region effects precede a common typed region. Swap the two stoup bindings and rename the continuation. |
| `notes/lab-assertions-theory.md` §§6.5, 8.2 | Exact framing (I9) suffices even for nondeterministic, divergent prefixes with nonblocking effects. The note leaves semantic sufficiency of (I3) without (I9) and derivability as separate questions. |

[LocalOutcomes](../../../Silmaril/SSA/LocalOutcomes/README.md) proves the (I9) case.
[PrimitiveExchange](../../../Silmaril/SSA/PrimitiveExchange/README.md) refutes the unrestricted
(I3) case. Totality and finite branching are **additional** hypotheses suggested in the
[coverage guide](../ssa-v2/assertions.md#executions). The results below concern semantic
validity. For the separate derivability question see the
[comparison of interpretations](../ssa-v2/comparisons/actions.md#m8-and-the-boundary-of-the-refutation).

## Applying the theorem

Import [`Silmaril.SSA.FiniteExchange.Thms`](../../../Silmaril/SSA/FiniteExchange/Thms.lean).
Names below are in `SSA.FiniteExchange`. The [definitions](../../../Silmaril/SSA/FiniteExchange/Defs.lean)
give the quantifiers in full.

1. Use `square_of_commute` on the agreement clause of §4.7 with a continuation
   returning the pair of primitive results. This gives `Square M a b w` including
   bound names and the final state. Conversely, `square_follow` extends that square
   to every finitely supported continuation, by equivariance and (I8).
2. For each prefix choose a predicate on its residual tree and owned resource.
   In `Cover`, a head must be authorized there and its step defined and nonempty
   in every frame. Each successor, taking bound names fresh for a finite support,
   preserves that frame and reestablishes the predicate. Use `cover_of_triples`
   to prove this from total **primitive** triples with supported postconditions
   implying the successor predicate. This permits the choices to depend on the frame.
3. In `Separated`, initialize both predicates on their preconditions. Prove the
   square on every state formed from two separately authorized parts and an
   arbitrary frame. For the note, take authorization to include membership in
   the appropriate real action set and a specification precondition on a subpart,
   with its ghost parameter. The parts and parameters may change during the run.
   Only the currently exposed arguments must be fixed during a swap.
4. Apply `m8` to the three `Ref.Der` typings, separation in every environment,
   and the joint restriction. It uses the usual soundness hypotheses
   (equivariance, no invented names, W1, W2, valid specifications and registered
   equations). It concludes `Ref.EqReg` for the note's nested bindings with
   `Ren.swap` on the continuation, on `(P₁ ∗ P₂) ∗ F`. Both triples and framed
   agreement are included. Arbitrary exit effects are allowed.

`FiniteAt` counts the nominal outcomes at each reachable primitive. Many
representatives of a fresh name can denote one outcome. `FiniteOn` quantifies
over every input satisfying the precondition and every compatible frame. There
is no common bound on branching or execution depth. In the total case,
`TripleTotal` excludes **every** divergent or blocked run in those frames.
Existence of a successful exit does not suffice.

`eqReg` accepts semantic triples and allows the joint restriction to vary by
environment. `agree` works directly on trees. `exchange` needs only one state,
an invariant `Guard` preserved by either prefix stepping, and the joint
restriction on the two orders ending in a return of the pair. In the first
alternative only absence of divergence of both orders is needed. None of these
interfaces assumes exchange of residual regions, locality, or a derivation of M8.

## Why finite branching works

The [proofs](../../../Silmaril/Proofs/SSA/FiniteExchange) truncate a tree at depth
n with divergence. Induction on n exchanges the two truncated orders by moving
their exposed heads next to each other and applying the primitive square.
Nonempty steps matter at the boundary, where a blocked head would suppress
divergence. Every fault and successful exit can be observed at a finite depth.
The proof treats faults first because a fault overrides the other observations.

For total prefixes, both orders exclude divergence by the framed triples.
Otherwise divergence of one order forces divergent truncations of the other
at every depth. At a node, for each positive depth collect the first outcomes that permit divergence
of the truncation. These nonempty sets decrease with depth. Since the first
set is finite, at least one outcome survives at every depth. Transport along nominal equality gives a *single*
fresh representative at which to continue coinductively. The proof establishes
agreement of the result pairs before binding the common continuation.

## One model, four tests

The [balance clients](../../../Silmaril/SSA/FiniteExchange/Balance/Thms.lean) reuse
`SSA.PrimitiveExchange` and its proofs of (I3) and failure of (I9).

| Prefixes | Outcome | Reason |
| --- | --- | --- |
| Tick loop and one tick | `Balance.loop_once` | Both branch finitely. The loop may diverge at zero. |
| One tick and seal | `Balance.once_seal` | Both have total typings. Seal can choose any positive budget at zero. |
| Tick loop and seal | `PrimitiveExchange.not_exchange` | `Balance.loop_seal` supplies separation, `loop_finiteOn` covers the loop, and `seal_typed` gives totality of seal. Sealing first prevents infinite ticking. `seal_unbounded` excludes finite branching. |
| Jump to debit and one tick | `Balance.not_exchange` | Both have total typings and finite branching. The apparent independent tick grades conceal an exhale. |

The third row refutes replacing `(total₁ ∧ total₂) ∨ (finite₁ ∧ finite₂)` by
`(total₁ ∨ finite₁) ∧ (total₂ ∨ finite₂)`.

The fourth row tests a feature of the **port**. In
[`Ref.EffAlg.fx`](../../../Silmaril/SSA/Krishnaswami/Ref/Judge/Defs.lean) a label
remembers only read-only, deterministic and nonblocking predicates.
[`Ref.Der.lam` and `app`](../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean)
therefore permit `debit_typed` to assign the tick grade to a jump into a block
that exhales exactly one unit. At balance two, debit first leaves one, where
tick must stop. Tick first can continue, leaving one for debit to consume.
The final zero distinguishes the orders. `not_separated` proves the missing
stepwise condition cannot hold.

The note's explicit exclusion of ghosts rules out this fourth example for
actual independent actions. The positive theorem uses stepwise authorization
explicitly. A translation from full syntactic effect bounds, including jumps
and changes of effect by equality, to such invariants is outside its scope.
The three flags alone cannot justify that translation.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.FiniteExchange.Balance.Thms
make check CHECK_TARGETS=+Silmaril.SSA.FiniteExchange.Balance.Thms
lake env leanchecker --fresh Silmaril.SSA.FiniteExchange.Balance.Thms
```

Save the following as `ExchangeClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ExchangeClient.lean`.

```lean
import Silmaril.SSA.FiniteExchange.Balance.Thms

open SSA SSA.Ref SSA.PrimitiveExchange SSA.FiniteExchange
open SSA.FiniteExchange.Balance

example : EqReg exits (forward loop once) (reverse loop once) inputs :=
  loop_once

example : EqReg exits (forward once commit) (reverse once commit) inputs :=
  once_seal

example : (∀ γ, Separated model.M (loop.den γ) (commit.den γ) Set.univ Set.univ) ∧
    (∀ γ, FiniteOn model.M (loop.den γ) Set.univ) ∧
    Der specs effects (.reg .tot exits commit .top (grade .seal)) ∧
    ¬ EqReg exits (forward loop commit) (reverse loop commit) inputs :=
  ⟨loop_seal, loop_finiteOn, seal_typed, SSA.PrimitiveExchange.not_exchange⟩

example : Independent (grade .tick) (grade .tick) ∧
    Der specs effects (.reg .tot exits debit .top (grade .tick)) ∧
    Der specs effects (.reg .tot exits once .top (grade .tick)) ∧
    (∀ γ, FiniteOn model.M (debit.den γ) Set.univ ∧ FiniteOn model.M (once.den γ) Set.univ) ∧
    ¬ EqReg exits (forward debit once) (reverse debit once) inputs :=
  ⟨independent _ _, debit_typed, once_typed, Balance.finite, Balance.not_exchange⟩

#print axioms SSA.FiniteExchange.m8
#print axioms SSA.FiniteExchange.Balance.not_exchange
```
