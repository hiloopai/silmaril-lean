# Run effects with separate destination tags

**[Neel Krishnaswami][notice]** specified these two effect clauses in
*ssa-v2*, `notes/concurrent/invariant-safety.md` §7 at
`0af874d6671c7b922dcf4a89ff9b70799fc559a2` (17 December 2026).
The Lean tree `0ed937bc61cfd7c8980bd703327f07ff17863439` is unchanged
from [`b386361f`](krishnaswami-relabel-sound.md). The [implementation][api],
proofs and counterexample here are Silmaril's. The [original pin][notice]
`80df7eaef18731316a51ccf036a32b6eb662b033`, segment judgements and
[decision 71 implementation](run-effects.md) retain their meanings.

The [author implementation and Silmaril’s equivalence proofs](krishnaswami-run-effects.md)
connect this API to the author’s region and label effects at `8534662a`.
The [deterministic sequencing proof](deterministic-sequencing.md) extends
stoup substitution to all three tags on the standard heap in either mode.

## What a typing promises

At each admitted input, take a finite set `D` supporting the arguments
and the owned part `p`. Write `≤` for `Pool.LeRet`, the five-observation
SC order on valid runs with no principal stop. [`EffAtR`][typing]
checks **both** of the following for each promised tag.

1. The runs are valid. Every result in the outbox goes to a destination
   promising that tag. The separate safety triple checks the assertion
   there. In partial mode it can choose an exit lockset.
2. The tree satisfies the corresponding [predicate][pred] at `p`.

| Predicate | Bound |
| --- | --- |
| `RoR` | `c ≤ ret e` for one destination **and value** `e`, or `c ≤ ⊥`. The choice is per input, common to all observers. |
| `DetR` | Choose finite extra names `s` and a base tree `b` supported by `D ∪ s`. At that larger reservation `c ≤ b.thrF`. On every compatible extension of the owned state, `b` is fault-free with one outcome modulo fresh names. Divergence counts. |
| `NbR` | Only the joint-deadlock observation must be below bottom. No reachable live pool off bottom can be stuck with its observer. This test alone guarantees neither validity nor termination. |

The destination check stays at `D`, even for `det`. Neither effect clause
reads the obligation token. [`Reg`, `Lab`, `Typed`][typing] keep
`scRuns` for partial safety and `scTot` for total safety. `Typed` covers
the two typing constructors of `CJudg`. Equations retain their own
interpretations. The choice of a single exit was open at decision 71.
Krishnaswami selects it in §7.1.

## Proof index

Names below are relative to `SSA.RunEffects.Reserved`. W1 is the
support-union law for joined resources. I0 excludes `some ∅` as the
result of a machine step. The thread model supplies formula equivariance.

| Claim | Checked result and limits |
| --- | --- |
| E1. Lower closure | [`UnitR.lower`][bounds], [`EffAtR.lower`, `Reg.sub`, `Lab.sub`, `eqEffect`][sub]. W1 suffices to transfer the tag check and the entire partial triple. Total subsumption requires the lower triple. |
| E2. End and uniqueness | [`exists_end`, `Admits.mem_post`, `ret_unique`, `not_bot`][end]. There must be a fitting start. W1 suffices for uniqueness and disjointness. [`EffAtR.ro_iff`][rules] folds the tag into the bound even without a start. |
| E3. Reversal | [`Ro.equiv_iff`][rigid] reverses both read-only bounds. [`rigid_of_exit`][base] reverses comparison to a deterministic base tree with an exit. [`DetR.rigid`][bounds] and [`eq_of_choice_det`][rules] use open-run totality of the upper program and return to the public reservation. |
| E4. Implications | [`RoR.unit`, `DetR.nb`, `NbR.iff_nb`][bounds]. The second implication uses W1, equivariance, I0 and support of the tree by `D`. It applies to the tree predicate. Destination tags are checked separately. |
| E5. Segment migration | [`fixed_of_segments`, `Typed.of_segments`, `Typed.of_derivation`][bridge]. Standard SC effects suffice in either mode under W1, equivariance, no invention, locality and I0. The derivation client requires valid specs and action effects and excludes both `eqEffect` rules at flag `false`. No converse for segments. |
| E6. Hiding names | [`Admits.supports_result`, `UnitR.forget`][forget], [`Reg.ex`, `Lab.ex`][struct]. W1 and equivariance suffice when `D` supports the program and part. The deterministic bound can retain hidden names. |
| E7. [Frame](comparisons/run-cong-frame.md) | [`NbR.frame`, `EffAtR.frame`, `Reg.frame`, `Lab.frame`][frame]. W1 suffices in either mode. The destination check supplies the no-fault domain needed to frame nonblocking. |
| §7.3 and §7.5 | [`Reg.roInv`, `slet_ro`, `Reg.acquireSeq`, `EffAtR.fork_join`][rules], [application, meet and narrowing][struct]. Immediate join uses W1, equivariance, fault freedom on both sides and `Tree.ChildStops` for the body. |

**Why E2 needs a premise.** A full unheld lock with an empty invariant
would need an inhabitant of that invariant in the lock table.
[`no_start_empty_lock` and `empty_lock_bot_le`][end] show that bottom
is then below every supported return. The [client][client] uses two
different results, 0 and 1. At a fitting start, an autonomous run
reaches the exact return configuration with the initial part. For E6,
permuting this run shows that every permutation fixing the code and part
fixes the result. When there is no start, use the bottom bound.

**Scope.** [`Reg.of_fixed` and `Lab.of_fixed`][sub] accept the earlier
decision-71 typings. [`Reg.fixed_iff`][rules] also gives the converse
in partial mode if the type promises `ro` or omits `det`.
Read-only invariance is partial and retains the invariant-or-destination
lockset condition. Sequencing and acquisition also use no invention and
locality. Deterministic reversal additionally uses I0 and excludes
autonomous divergence and deadlock at open observer endpoints. This
release does not derive that totality premise from `scTot`, general
deterministic sequencing or feedback, or soundness of a replacement
calculus. It makes no release/acquire transfer claim.

## Try the heap lock

The [same program][lock] establishes the held-resource post at every
legal fraction. A stationary observer can hold the complementary share
at every proper fraction, regardless of the extra names chosen by a
deterministic witness.

```lean
module

import Silmaril.SSA.RunEffects.Reserved.Thms

open SSA SSA.RunEffects SSA.RunEffects.Example

example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    Reserved.Typed (𝓔 := Designated.SC.Std.eff ℕ)
      (.reg .part (after x hx hu) takeLock (before x hx hu) Fx.nbOnly) ↔ x = 1 :=
  Reserved.Example.nb_iff (A := ℕ) x hx hu
```

The [client][client] also migrates Krishnaswami's write of 1 over 0
with `det` and `nb`, and gives all three tags to a [two-exit label][round]
that forks, joins and discards the fresh thread ID.

```sh
lake build --wfail +Silmaril.SSA.RunEffects.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms \
  +Silmaril.SSA.Refinement.UniformSwap.Example.Thms
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/ReservedEffects.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffects.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffects
make check CHECK_TARGETS='+Silmaril.SSA.RunEffects.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/RunEffects/Reserved/Thms.lean
[typing]: ../../../Silmaril/SSA/RunEffects/ExitTags/Defs.lean
[pred]: ../../../Silmaril/SSA/RunEffects/Reservation/Defs.lean
[bounds]: ../../../Silmaril/SSA/RunEffects/Reservation/Thms.lean
[sub]: ../../../Silmaril/SSA/RunEffects/ExitTags/Thms.lean
[end]: ../../../Silmaril/SSA/RunEffects/Return/Thms.lean
[rules]: ../../../Silmaril/SSA/RunEffects/EffectRules/Thms.lean
[rigid]: ../../../Silmaril/SSA/RunEffects/Bounds/Thms.lean
[base]: ../../../Silmaril/SSA/Refinement/DeterministicPools/Thms.lean
[bridge]: ../../../Silmaril/SSA/RunEffects/SegmentBridge/Thms.lean
[forget]: ../../../Silmaril/SSA/RunEffects/Forget/Thms.lean
[struct]: ../../../Silmaril/SSA/RunEffects/Structural/Thms.lean
[frame]: ../../../Silmaril/SSA/RunEffects/Frame/Thms.lean
[lock]: ../../../Silmaril/SSA/RunEffects/ReservedLock/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/ReservedEffects.lean
[round]: ../../../Silmaril/SSA/Refinement/UniformSwap/Example/Thms.lean
