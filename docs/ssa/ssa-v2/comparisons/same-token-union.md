# O1 · Can a common token make total witnesses uniform?

**No.** Two inputs with the same level-zero lock address, the same
ceiling zero and no held locks defeat both amalgamation (A∪) and
the uniform reading of the total loop rule.

[**Neel Krishnaswami**][notice] posed these questions in *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 (O1), especially (c),
at `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`. The O1 discussion
is unchanged at `ff77e9047eafd3ef8dc127ac841d28152639861d`.
The example, loop and proofs below are independent Silmaril work
from 17 December 2026 in his standard sequentially consistent heap.

## What varies?

Import [`Silmaril.SSA.SameToken.Thms`][api]. Names below are in
`SSA.Pool.SameToken`. At fixed addresses ℓ and a, the [region][data]
takes ℓ, reads a, releases ℓ and returns the value. On input i the
principal owns the whole unheld lock ℓ. Its invariant specifies the
single heap cell a containing i. The common post at value x asks for
that same lock with the invariant specifying x and the original token.

[**`Example.probe_eq`**][read] proves that the region agrees with
returning i on all five run observations. Thus a bare return bounds
each singleton uniformly. A [uniform bound][bounds] on their union
would choose one tree before learning which part or reservation it
must work on.

| Common token for two distinct numbers | [Result][ex] |
| --- | --- |
| `obs 0 ∅` | `counterexample` gives both singleton bounds and pointwise bounds on the union. `no_common` excludes every shared tree even at a fixed reservation containing ℓ and a. |
| Absent | The same failure. The [token test][obs] includes ceiling zero with empty lockset. |
| `obs m ∅` | `uniform_iff` gives a uniform bound exactly when `0 < m`, including top. In that case `probe_total` gives the original tree the [total triple][pt]. |

The positive result is specific to this family. See also the
[common-ceiling example with different held levels](equal-ceiling-union.md)
and the [whole and half shares](coherent-union.md).

## Why no other tree works at zero

A tree could destroy ℓ to reveal the protected number. But the post
requires the original lock address. The reservation prevents fresh
allocation there. [`zero_meet`][zero] isolates the more general
obstruction. It assumes no held cells in formula resources, a fixed
lock map for each formula and an [exposed key][relation] that no
nested invariant can supply. The two inputs differ only in the
formula attached to that key.

The [proof][impl] follows the total safety rules. Acquisition and
join require a level strictly below zero. Identical fork and new-lock
formulas cannot take a share of the differently annotated key.
Precision aligns their remaining resources. Destruction can lose the
key, but then the principal cannot recover it. For any return
retaining the key, the same value with the other annotation must
meet the other post. `Example.fixedLocks` covers every standard
formula, even points-to-any. [`return_mem`][exit] uses a fitting
start and the comparison to force just such a return. Its value
cannot describe both invariants.

## Fitting, initial and reachable

`Example.entry` gives a fitting start above every reservation.
There are no held cells, so `HeldInv` holds and ∅ records the exact
held levels. The [client][client] checks that the two alternatives
cannot be subparts of one physical part. They use different tables.

[`Example.reachable`][reach] takes distinct ℓ, a and thread name t.
For each number separately, a closed tree supported by ∅ allocates
a, then creates ℓ. Two solo steps from an empty heap and table reach
the probe with the stated physical part and an empty observer.

The [closed principal][initial] starts without a lock and with
`obs ⊤ ∅`. Pool states omit the logical token. The two steps
therefore establish physical reachability only. They give no
initialized derivation assigning ceiling zero. Keeping the initial
token at the probe gives a common witness.

## A loop that hides the choice

The [loop][loop] instantiates [`fixTotal`][rule] with an equivariant
two-valued ghost and a well-founded strict order. Its body ignores
the unit argument and exits left with the protected value. The
handler is the identity. There is no recursive call.

- [`Iteration.body_total` and `handler_total`][it] give uniform
  witnesses for the semantic premises. The body witness can use the
  ghost in its environment. `body_effect`, `handler_effect` and
  `loop_effect` check the full run effects, including exit labels.
- `hidden` identifies the existential entry with the union.
  `loop_den` computes the fixed point. `loop_separation` proves
  pointwise success and uniform failure at every environment and
  argument. `not_loop` refutes the uniform semantic conclusion.

This closes the compatible-input gap of the [earlier loop example](uniform-total.md).
It supplies no syntactic derivation of the premises and leaves
[iteration under coverage](total-variant-loop.md) intact.
[Equational `Unif`](krishnaswami-fix-unif-runs.md) compares loops
along a change of feedback state. The failure to select a total upper
tree here has no bearing on that equality law.
Krishnaswami’s [decision 74](krishnaswami-partial-ro.md) retains the
conditional uniformity premise and restricts read-only framing to partial typings.

## Reproduce

```sh
p=Silmaril.SSA.SameToken.Thms
lake build --wfail "+$p" +Silmaril.SSA.UniformTotal.Thms +Silmaril.SSA.CoherentUnion.Thms +Silmaril.SSA.EqualCeiling.Thms
for topic in same-token-union equal-ceiling-union coherent-union uniform-total; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/$topic/Client.lean" || exit 1
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 SameToken
lake env leanchecker --fresh "$p"
make check CHECK_TARGETS="+$p"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/SameToken/Thms.lean
[data]: ../../../../Silmaril/SSA/SameToken/Read/Defs.lean
[read]: ../../../../Silmaril/SSA/SameToken/Read/Thms.lean
[ex]: ../../../../Silmaril/SSA/SameToken/Example/Thms.lean
[bounds]: ../../../../Silmaril/SSA/UniformTotal/Defs.lean
[obs]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Obs/Defs.lean
[pt]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/ValidTot/Defs.lean
[zero]: ../../../../Silmaril/SSA/SameToken/Zero/Thms.lean
[relation]: ../../../../Silmaril/SSA/SameToken/Zero/Defs.lean
[impl]: ../../../../Silmaril/Proofs/SSA/SameToken/Zero.lean
[exit]: ../../../../Silmaril/SSA/UniformTotal/Exit/Thms.lean
[reach]: ../../../../Silmaril/SSA/SameToken/Reach/Thms.lean
[initial]: ../../../../Silmaril/SSA/KrishnaswamiTotalRuns/Conc/ClosedBelow/Thms.lean
[loop]: ../../../../Silmaril/SSA/SameToken/Iteration/Defs.lean
[it]: ../../../../Silmaril/SSA/SameToken/Iteration/Thms.lean
[rule]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Rules/Thms.lean
[client]: ../../../../tests/ssa/same-token-union/Client.lean
