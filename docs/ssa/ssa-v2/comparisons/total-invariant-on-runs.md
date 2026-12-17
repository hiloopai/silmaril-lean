# A total fork/join can lose an invariant in the safety proof

A read-only effect on runs cannot justify unrestricted `roInv` in
total SC mode. The rule fails even with a **lockset-free invariant**,
an empty separating frame and a program that actually returns.
At the same input and output the partial rule on runs succeeds.

[Neel Krishnaswami][credit] gives this counterexample in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.3 (G1). Section 7.8 asks
about restricting the rule to partial SC. His
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`91606423ed9193770e48350c67aa21fd6071f21c` takes
`(scTot T).RoInvAtR .tot` when `roInv` is enabled. Silmaril's
[formalization][api] of 17 December 2026 disproves that premise for
the standard heap. It uses the [revised rule set][rules] and the
[author's SC run effects][effects].

## Which post fails?

Start with one cell containing zero. Transfer it to a child that
immediately exits. Join, then return unit. Both transfer formulas say
only that the cell exists. The [typed example][defs] gives the parent
an obligation at infinity with empty lockset so the join at level zero
is legal. The invariant demands the zero cell and a token with
arbitrary lockset.

| Claim | Public result in `SSA.RunEffects.TotalInvariant` |
| --- | --- |
| The original rules give the fork/join a total type with the wide post, and equate it to two serial returns. | `typed`, `linear`, `equation` |
| Transfer across that outer equation gives the receiver all three run effects. It retains its own total triple. | `receiver` |
| The strengthened input is inhabited. A closed execution returns with exactly the original cell. | `admits`, `ends` |
| Requiring the zero cell at exit works for partial validity on runs. It fails for both forms of threadwise SC safety. | `partialInvariant`, `not_threadwise`, `not_total`, `counterexample` |

[The proof][proof] uses Krishnaswami's `Pool.fjThen_not_safeD`.
Threadwise safety at a join checks the continuation at **every**
deposit allowed by the child's post. With a cell containing one,
return cannot establish the strengthened post. Total safety implies
threadwise safety after forgetting the level and lockset. On runs
the join receives the actual deposit. No thread writes one.

## What this means for derivability

The equation has flag `true`. In the frozen calculus **no** read-only
total type at the wide post is derivable. Otherwise the original
`roInv` and [standard soundness][sound] would give the refuted
total conclusion. Likewise the same equation cannot have flag
`false`, since the original `eqEffectReg` would derive that
read-only total type. These are `not_derivable` and `not_inner`.

The [earlier N5 example][n5] includes a discarded heap read and
compares transfer annotations. Here the two annotated terms are
fixed, there is no read, and the negative claim concerns the
full total typing. The result makes no claim about RA.

See the [standard SC judgment on runs](standard-semorder.md) for the
conclusion of Krishnaswami’s soundness theorem and the exact total
premise refuted by this example.

## Reproduce

```lean
module
import Silmaril.SSA.RunEffectInvariant.Thms

open SSA SSA.Designated.Ref SSA.Designated.SC SSA.RunEffects.TotalInvariant

example : (scRuns T).ValidReg target parallel start ∧ ¬ (scTot T).ValidReg target parallel start :=
  ⟨partialInvariant.1, not_total⟩

example : Der (.eqReg true post parallel serial pre) ∧ ¬ Der (.eqReg false post parallel serial pre) :=
  ⟨equation, not_inner⟩
```

```sh
lake build --wfail +Silmaril.SSA.RunEffectInvariant.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/Invariant.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffectInvariant.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffectInvariant
```

The [client][client] negates the universal total rule at this context.
It also constructs a name reservation for the return observation.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunEffectInvariant/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunEffectInvariant/Defs.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RunEffectInvariant/Join.lean
[rules]: ../krishnaswami-run-order.md
[effects]: ../krishnaswami-run-effects.md
[sound]: run-effect-sound.md
[n5]: join-invariant.md
[client]: ../../../../tests/ssa/run-effects/Invariant.lean
