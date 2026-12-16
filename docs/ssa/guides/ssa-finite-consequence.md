# One equation separates monadic and categorical SSA consequence on Set

**A loop argument rewrite can hold in every monadic model satisfying
one side condition and fail in a categorical model satisfying the
same condition.** This settles the finite-premise question in the
[same-base comparison](ssa-same-base-consequence.md). Both examples
use exactly the same finite signature.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
wrote the original calculi, indexed Elgot Freyd laws, relational
semantics and compiler translations in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The model with ideals,
the rewrite and the separation proofs are new Silmaril work.
They leave the port unchanged.

## The optimization

The [original signature](../../../Silmaril/SSA/SameBaseConsequence/Defs.lean)
has one sort A, pure `start : 1 → A` and `next : A → A`, and effectful
`step : A → 1 + A`. The premise `Freeze.invariant` is the single
native equation `step(next(x)) = step(x)` in context `x : A`.
It compares denotations as **whole computations**. No equations
about individual numerals are supplied.

The rewrite changes one operand of the effectful instruction in this
loop. The code on the right calls `step(start(()))` on every visit.
It does not hoist or remove the call.

```text
Original                             Rewritten
x ← start(())                        x ← start(())
loop                                 loop
  match step(x)                        match step(start(()))
  | left  u → return u                 | left  u → return u
  | right _ → x ← next(x)              | right _ → x ← next(x)
```

[The closed conclusion](../../../Silmaril/SSA/FiniteConsequence/Rewrite.lean)
is `Freeze.rewrite`. The loop ignores a right reply's payload.
Both programs use the same branch structure. The premise and
conclusion have identity links and use impure computation equality.

| Premises for this rewrite | All strong Elgot monads | All indexed Elgot Freyd backgrounds |
| --- | --- | --- |
| `{invariant}` | Entailed | Refuted by `witness` |
| Empty | Refuted by the powerset interpretation | Refuted by ordinary relations |

Both columns fix `V = Type u` and the same computation universe u,
for every u. They quantify over all interpretations, including the
whole range of sort assignments and pure primitives. No type is
required to denote the natural numbers. The side condition is
satisfiable even with nondeterministic monadic effects.

## Why the side condition suffices for monads

In a representation, `step` is a function into the object representing
computations of its result type. Ordinary induction gives equality
of the two calls along every iterate of `next` from `start(())`.
Function extensionality gives equality on the whole external
countable orbit. This is `Freeze.along_of_invariant`.

A common loop on a counter retains the call, returns on the left
tag, and increments the counter on the right tag. Mapping the
counter to the corresponding state simulates each program.
`Freeze.rewrite_of_along` uses indexed uniformity and applies to
any categorical model with equality on the whole orbit. This is a
sufficient condition for a categorical compiler proof. No assumption
of termination or of a least fixed point is used.

## A categorical interpretation that distinguishes the loops

The [new background](../../../Silmaril/SSA/FiniteConsequence/Elgot.lean)
pairs Krishnaswami's set of possible returns at each input with
an **ideal of sets of inputs**. The empty set is small. A union of
two sets is small exactly when both sets are small. Consequently,
smallness passes to subsets but need not pass to infinite unions.

* A pure computation is small on every set. Reindexing tests the
  image of the input set. Sequencing checks the first computation
  there and the second on all environments obtainable from it.
* A case checks the left and right inputs separately. A loop
  checks the body on the entire set of reachable environments,
  including the initial ones and all finite prefixes of runs.
  Finite returning runs determine its return relation.
* The indexed laws include fixpoint, naturality, codiagonal and
  uniformity. Pure simulations project and lift continuing edges,
  so image commutes with reachability. Flattening two nested loops
  visits the same states as collecting their prefixes in two stages.

In `Freeze.witness`, interpret A by the natural numbers with zero
and successor. Every reply is possible. The call is small on exactly
the finite sets. Successor preserves and reflects finiteness, so the
invariant holds on **every input set**. Any finite number of
continuations is possible from zero. One program presents every
natural number to the call and the other presents only zero.

`Freeze.small_iff` characterizes smallness by finiteness of the
argument's range. `result_returns` shows that both closed programs
can return unit. The failure concerns equality of effects, so a
validator checking only possible returns would miss it.

## API and limits

Import `Silmaril.SSA.FiniteConsequence.Thms`. In its `Freeze` namespace,
`separation` gives the two consequences and `monadic_satisfiable`
rules out vacuity. `label_separation`, `lexical_separation`,
`anf_separation`, `strict_separation` and `program_separation`
transport the singleton premise and the rewrite together. Checked
flat SSA includes the dominance derivation chosen during erasure.

Without the side condition, a relational step that exits only at
state one refutes the rewrite. The original can return after one
continuation. The rewritten program never sees the exit.
`monadic_not_valid` transfers this countermodel via the powerset
representation. The earlier countable example still needs all its
premises within that family. The [principal ideal construction](ssa-principal-consequence.md)
transports every unconditional failure in this ideal background to
a monadic model. A [cost-sensitive loop equation](ssa-unconditional-consequence.md)
separates premise-free validity in the original factorial signature.

```lean
module
import Silmaril.SSA.FiniteConsequence.Thms

open Silmaril.SSA.SameBaseConsequence Silmaril.SSA.FiniteConsequence.Freeze

example : (Orbit.monadic Type).Entails {invariant} rewrite ∧
    ¬ (Orbit.categorical Type).Entails {invariant} rewrite := separation

example : ¬ (Orbit.monadic Type).Entails ∅ rewrite := monadic_not_valid
```

[Additional clients](../../../Silmaril/SSA/FiniteConsequence/Checks.lean)
check the exact signature and judgments, observations and erasure.
Source correspondences in Krishnaswami's *ssa-v2* include
`notes/proofs.md` §§1.1–1.9, 3.1, 5 and
`lean/SSA/{Cat/IndexedFreyd,Model/Rel,Iter/Sem,Trans/Denot,Ord/Strict,Ord/Erase}.lean`.

```sh
lake --wfail build +Silmaril.SSA.FiniteConsequence.Checks
make check CHECK_TARGETS=+Silmaril.SSA.FiniteConsequence.Checks
lake env leanchecker --fresh Silmaril.SSA.FiniteConsequence.Checks
```
