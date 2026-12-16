# Which typings does M9 need?

**Neel Krishnaswami’s** *ssa-v2*, base §§4.1, 4.9, presupposes precision
and the partial typing of both sides of fix-ignores. Theory/proofs §5.5
gives the deterministic semantic argument. The [notice][notice] identifies
the pin `80df7eaef18731316a51ccf036a32b6eb662b033`. The [earlier semantic
proof][semantic] allows nondeterministic rounds and assumes separate
typings for the original body and handler. This page describes new
reflection results and an independent derivation for silent loops.

**Result.** In the original nominal model, given precision and the printed
round equation, the conclusion holds **if and only if either loop endpoint
is partially typed**. No admissible nominal interpretation separates
the defined rule. Omitting both typings gives a false rule, even under
`Std.specs`. General syntactic derivability with defined endpoints remains
open.

## Proof index

Use namespace `SSA.ResetReflection`. Write `M = inv P Q`,
`t_Q = onBack Q t` and `f = fix s t`. The printed premise compares
`t_Q` with `hv Q t_Q` at stoup `K & M` and input `M`.

| Question | Checked result |
| --- | --- |
| Can back-edge havoc hide an unsafe or ill-typed round? | [`safe_iff`, `exit_of_safe`, `frame_iff`, `reflect_triple`, `round_iff`][api]. Raw and modified rounds have equivalent partial typings at the same contracts. |
| Does the printed premise require a typing of the handler on all of `K`? | [`agreement`, `defined_iff`, `endpoint_iff`][api]. The premise alone gives outcome agreement. Either endpoint typing gives semantic equality, including both typings. |
| Can a model satisfying the port’s soundness hypotheses refute the defined syntactic rule? | [`of_der`][api] takes the two derivations of the round equation and the raw loop typing and yields semantic `Ref.EqLab`. It does not produce an equality derivation. |
| What fails if both §4.1 typings are omitted? | [`Exit.premise_alone`, `neither_endpoint`][exit]. With a numeric cell, the [two-round loop][cell] can return that cell. The caller requires an empty local heap. The premise is derivable, the conclusion is underivable and the outcomes still agree. Both contracts are inhabited. |
| Can the handler fail its separate typing while the equation is derivable? | [`Exit.untyped_handler`, `unused_exit`][exit]. The same handler and contracts work for a silent cycle. [`silent_map`, `silent`, `silent_stoup`][silent] derive this case in `Ref.Der` without primitive equations. |

## Why reflection holds

A nonfaulting exhale witnesses a `Q` part. Removing it makes room for
refill, so a safe reset has an exit with private names avoiding any chosen
finite set. Precision fixes the decomposition of each whole state. A
concrete reset keeps the argument and remainder, so a decomposition into
`P ∗ Q` and a particular external frame exists before the reset exactly
when it exists afterwards.

[The proof][round] takes a representative of each original exit fresh
for the frame and environment. On a recursive exit, safety of the modified
round ensures safety of the reset. Extend the run by one fresh reset exit,
apply the modified triple, then recover the original framed postcondition.
Ordinary exits pass through unchanged. The forward typing implication was
already proved in `FixIgnores.typ_onBack`.

Apply semantic M9 to the recovered body with the identity handler. Agreement
of prefixes survives composition with any supported handler, even one
that faults. This proves agreement for `f` and `hv Q f`. A partial
typing transfers along that agreement. The proof uses equivariance,
no invention of free names, W1 and W2. It allows name-bearing arguments,
arbitrary frames, blocking, nondeterminism and divergence.

## The syntactic boundary

For a body that only jumps back, [the derivation][silent-proof] uses
the **same silent body** for both rounds of §4.6. Both have effect `1`.
Product β proves the square and the second disjunct of `fixSim` applies.
The change of state can have any effect if it is total. For precise havoc,
effect substitution and the endpoint typings suffice. At the identity
handler even those typings follow. The [reset itself cannot have a
deterministic annotation][spin] in the cell example.

This discharges the silent example of [the removal proof][removal] in
the original `Std.specs`, whose region-equation field is empty. The
earlier `ResetSimulation.Cell.signature` adds free-exhale and havoc-free
for its arbitrary-body result. Neither is used here.

There is a stronger obstruction than the lack of a nonblocking effect for
inhale. At the matching cell contract, the two-round body and its entry
reset both admit multiple outcomes. [`Exit.direct_impossible`][exit]
excludes **both** disjuncts of the §4.6 effect test for every choice of
target body, even with a nonblocking effect for that body. The same
example has a derivation by the [reset-prefix rule][prefix]. The
obstruction concerns direct simulation with the original reset. Semantic
reflection supplies neither syntactic cancellation nor completeness for
`Ref.Der`.

## Reproduce

[Public clients][clients] exercise the soundness bridge, the derivation and
the failed typing.

```sh
root=Silmaril.SSA.ResetReflection.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```

```lean
import Silmaril.SSA.ResetReflection.Examples

open SSA.ResetReflection

#print axioms defined_iff
#print axioms of_der
#print axioms silent_stoup
#print axioms Exit.premise_alone
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[semantic]: ../../../../../Silmaril/SSA/FixIgnores.md
[api]: ../../../../../Silmaril/SSA/ResetReflection/Thms.lean
[exit]: ../../../../../Silmaril/SSA/ResetReflection/Exit/Thms.lean
[cell]: ../../../../../Silmaril/SSA/FixIgnores/HeapExample/Thms.lean
[silent]: ../../../../../Silmaril/SSA/ResetReflection/Silent/Thms.lean
[round]: ../../../../../Silmaril/Proofs/SSA/ResetReflection/Round.lean
[silent-proof]: ../../../../../Silmaril/Proofs/SSA/ResetReflection/Silent.lean
[spin]: ../../../../../Silmaril/SSA/ResetSimulation/Spin/Thms.lean
[removal]: reset-simulation.md
[clients]: ../../../../../Silmaril/SSA/ResetReflection/Examples.lean
[prefix]: ../../../../../Silmaril/SSA/ResourceLaws/Cell/Thms.lean
