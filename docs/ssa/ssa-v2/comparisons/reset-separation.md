# Defined M9 and the base derivation rules

**Neel Krishnaswami** wrote *ssa-v2*, including the source calculus, nominal
semantics and soundness proofs. See the [notice][notice] for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The following separation is new.
Base §4.9 and theory §5.5 distinguish the semantic result from a derivation.

**The defined rule is not uniformly admissible in `SSA.Ref.Der`.** There is
a sound signature in which the premise and both endpoint typings are derivable
but the conclusion is underivable. In the original semantics the conclusion
is true. [ResetReflection][reflection] gives that implication in general.

## What the witness uses

The heap is empty or holds one exclusive token, red or blue. The assertion
`Q` owns the token without specifying its color. A given heap has at most
one decomposition satisfying it. A refill can choose either color.

The loop argument is unit. Both exits have contract `M = inv emp Q`.
The body `t` exhales the token, inhales a token with a binary result, then
exits on left or recurs on right. The exit handler is the identity.
Write `t_Q = onBack Q t`. Only the recursive arm of `t_Q` resets the token.

| Source obligation | Evidence in [the header][api] |
| --- | --- |
| §§4.1, 4.9. Precision and partial typings of the raw round, both premise terms and both loops | `precise`, `rounds bare`, `prefixed bare`, `defined bare` |
| §4.7. Signature equations, including substitution and framing | `machine_laws`, `action_valid`, `schema_valid`. [The signature][defs] adds exactly the region body of `t_Q = hv Q t_Q`. [Validity][test] uses equation-free typings and `ResourceLaws.discard_refill`. |
| §4.9. Derivable premise and failure of the defined implication | `premise` uses `Der.ax` and lambda congruence. `counterexample` includes the typings, `conclusion_valid` and `not_derivable`. |
| §4.6. Alternative derivations through other loop states or intermediate effects | `respects` covers every constructor, including both simulation tests and well-founded uniqueness. |

The extra equation is loop-free and is a parameter of `Ref.Specs`.
Its nominal validity is proved independently. The scheduler is the only real
operation and has no primitive-call typing domain. The witness uses ghost
instructions. This does **not** show that the premise is derivable with
`bare`, or settle admissibility for the fixed standard heap `Std.specs`.
Neither [free-exhale nor havoc-free][cell] is registered here.

## Why every proof fails

The [auxiliary test][defs] runs the same trees with a clock. Reset changes an
unbounded clock to an arbitrary finite budget and leaves finite budgets
unchanged. A recursive choice decrements a positive budget or preserves the
unbounded clock. Exit sets the budget to zero. Thus reset commutes with one
recursive choice, and two resets equal one. The modified round passes the
test, including all its finite observations. Yet only the unprefixed loop
can recurse forever from the unbounded clock. See [the clock calculation][shadow],
`divergence_gap` and `bounded`.

The clock changes the ghost transitions. It supplies an invariant of proofs.
The nominal soundness theorem fixes the ghost operations and excludes this clock.
The [induction][induction] uses the following facts.

- [Projection][projection] sends executions to nominal ones and lifts framed
  contracts. [Effect predicates][effects] additionally require an observation
  and preservation of the clock on every finite exit. Equality can transfer
  this invariant to a different term.
- [Commuting inhales][squares] cannot both change the clock. A clock-changing
  inhale occupies the entire token. [Replacement][replacement] uses
  nonblocking, totality and uniqueness of the nominal specification outcome.
- [Simulation][sim] and [uniqueness][loops] use the original machine theorems
  on lifted posts. The test quantifies over visible frames and arbitrary
  terms, including those with names. It imposes no restriction to direct
  simulations or to the syntax of the example.

## Reproduce

[Import examples][clients] include the negation of the rule quantified over
bodies at this contract.

```sh
root=Silmaril.SSA.ResetSeparation.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```

```lean
import Silmaril.SSA.ResetSeparation.Thms

open SSA.Ref SSA.ResetSeparation Silmaril.SSA.FixIgnores

example : EqLab (M (Γ := [])) loop (hv Q loop) M ∧
    ¬ Der sg E (.eqLab (M (Γ := [])) loop (hv Q loop) M) :=
  ⟨conclusion_valid, not_derivable⟩

#print axioms SSA.ResetSeparation.respects
#print axioms SSA.ResetSeparation.counterexample
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[reflection]: reset-reflection.md
[cell]: reset-simulation.md
[defs]: ../../../../../Silmaril/SSA/ResetSeparation/Defs.lean
[api]: ../../../../../Silmaril/SSA/ResetSeparation/Thms.lean
[clients]: ../../../../../Silmaril/SSA/ResetSeparation/Examples.lean
[test]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Test.lean
[shadow]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Shadow.lean
[induction]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Invariant.lean
[projection]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Projection.lean
[effects]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Predicates.lean
[squares]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Squares.lean
[replacement]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Replacement.lean
[sim]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Simulation.lean
[loops]: ../../../../../Silmaril/Proofs/SSA/ResetSeparation/Loops.lean
