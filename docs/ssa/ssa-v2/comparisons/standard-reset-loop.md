# Precise reset elimination in the standard heap

**The base fix-ignores rule is not admissible in the fixed standard
calculus.** There is a precise reset with an inhabited input, a derivable
round equation and two derivably typed loop endpoints. The loop equation
is nominally valid and has no derivation. Even the original round has the
same nominal outcomes as a pure back jump on every compatible frame.

**[Neel Krishnaswami][notice]** wrote *ssa-v2*, including the original
label calculus, nominal model and soundness proofs. At revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, base §§4.1 and 4.9 give
the typing convention and the rule. Theory and proofs §5.5 give the
deterministic semantic argument. The base and proof notes are identical at
`8f8ab9a13a7dcc8efa26612c9f074a36c7fd6642`. The revised theory retains
the distinction between soundness and derivability. The counterexample,
derivation test and nonadmissibility proof here are new Silmaril work.
They preserve the author's semantic result and the stronger
[semantic reflection theorem][reflection].

## Exact question

Use `SSA.StandardResetLoop` with the historical `SSA.Ref.Der`,
`Std.model ℕ`, all five `Std.specs ℕ` contracts and
`HeapTypicality.effects ℕ`. The region-equation table is empty. The
[previous local obstruction][old] uses the same calculus.

Write `M = inv P Q`, `d = onBack Q t` and `f = fix s t`. The premise
compares `d` with `hv Q d` under stoup `K & M` and input `M`.
The conclusion compares `f` with `hv Q f` under stoup `L` and input
`M`. In particular the loop iterates **the original body** `t`.
The example takes the identity handler. It satisfies both partial typings
required by §4.1 and even a total typing for the original round.

| Public result | What it checks |
| --- | --- |
| [`precise`, `same_domain`, `inhabited`, `rounds`, `endpoints`, `premise`][round] | The actual inputs, both sides of the premise and both endpoints in the fixed signature |
| [`agreement`][round] | Nominal `EqLab` and agreement in the earlier one-bit test |
| [`reset_identity`, `singleton`, `body_agrees`][api] | Precise reset on a subsingleton combined input leaves all framed outcomes unchanged |
| [`total_round`, `semantic_effects`, `no_effect`][api] | Total typing with effects forgotten, semantic effect 1, and failure of any ro, det or nb annotation for the round |
| [`respects`, `distinguishes`, `not_derived`, `separation`][api] | Invariance under all rules and failure of the loop equation for **any** output contract at this input |
| [`Examples.no_rule`, `earlier_test`, `deterministic_gap`, `broad_identity`][clients] | Named clients, including the negation of the universally quantified rule |

## Why the premise is derivable

The [construction][defs] uses three locations and a unit argument.
An edge owns 0 at its source and 1 at its destination. The smaller
assertion is the earlier directed triangle. The wider assertion adds an
alternative on the first two vertices with values 2 and 1. Different
alternatives disagree on a shared cell, so the wider assertion is
precise. The held part owns 0 at the first vertex. On distinct vertices
only the opposite edge fits beside it, for either assertion. On the
sample input the heap contains 0, 0 and 1 at addresses 0, 1 and 2.

The body resets the triangle and jumps back. Its modified version
therefore resets the triangle and then the wider assertion. By
[absorption and product β][premise], this is equivalent to just resetting
the wider assertion and jumping back. Idempotence proves the premise.
There is no extra round equation.

The combined input has at most one local heap for each environment
and argument. The [identity proof][pure] uses preservation of the
external frame and fresh exit representatives to show that any precise
reset with this property is nominally an identity. The example thus
distinguishes semantic determinism from **deriving** a deterministic
effect. The example does not settle the rule strengthened with a
derivable deterministic annotation on the body.

## How the equation fails

The previous bit test observes marks only at finite exits and preserves
ordinary possible divergence. `StandardReset.cannot_separate` proves it
accepts every such loop instance with a derivable premise.
The [new test][obs] uses the same trees, actions and nominal step outcomes.

- A mark is the earlier spread unit inhale. For each name, some
  nonempty member of the family avoids that name, and the family has
  multiple members. A marked action is banned if **any** member contains
  the numeral 2, even one incompatible with the current frame.
- `Move` selects a nominal step with private names fresh for any
  prescribed finite set. `Scan` is inductive. `May true` tests finite
  returns without banned steps, remembering whether a mark has occurred.
  [`may_off` and `select`][obs-api] connect the tests to fresh exits.
- `Productive` is coinductive. Each renewal requires a finite scan
  starting with a clear bit, reaching a set bit and another state of
  the coinduction. Thus progress must recur. Silent divergence alone
  does not suffice. On supported trees `productive_diverges` gives
  ordinary possible divergence.

In the [witness][witness], exhale and refill of the opposite edge
return to the very same heap and tree with a new mark each time.
The prefixed wider inhale is banned immediately. This distinguishes
two nominally equal divergent computations. The test is a logical
invariant of derivations. It does not change or extend the nominal
machine's outcome type.

The [induction][induction] checks every constructor of `Ref.Der`.
[Equality][test] preserves both tests on all visible frames. Any of
the three effect predicates excludes productive runs and makes finite
tests agree with observation switched off. Marking and banning are
[upward closed][absorb] under the entailment used by havoc absorption.
Precision and availability prevent cancellable inhales from being marked.

The [loop proof][renewal] allows silent back edges and productive runs
inside nonreturning rounds. The [one-round square][square] transports
finite observations. For a total deterministic simulator, evaluation
on supported postconditions [selects one successor up to renaming][link].
The square transports each renewal in both directions. In the
[other simulation case][sim], the two body effects exclude renewed
progress and the total simulator cannot contribute divergence.
These arguments require neither a restriction on intermediate labels
nor an assumption that all loop typings are deterministic.

## Reproduce

```sh
root=Silmaril.SSA.StandardResetLoop.Examples
old="+Silmaril.SSA.StandardReset.Examples +Silmaril.SSA.ResetReflection.Examples"
lake build --wfail "+$root" $old
make check CHECK_TARGETS="+$root $old"
lake env leanchecker --fresh "$root"
```

```lean
import Silmaril.SSA.StandardResetLoop.Examples

#print axioms SSA.StandardResetLoop.respects
#print axioms SSA.StandardResetLoop.separation
#print axioms SSA.StandardResetLoop.Examples.no_rule
#print axioms SSA.StandardResetLoop.Examples.deterministic_gap
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md#original-import
[reflection]: reset-reflection.md
[old]: standard-reset.md
[defs]: ../../../../Silmaril/SSA/StandardResetLoop/Defs.lean
[round]: ../../../../Silmaril/SSA/StandardResetLoop/Round/Thms.lean
[api]: ../../../../Silmaril/SSA/StandardResetLoop/Thms.lean
[clients]: ../../../../Silmaril/SSA/StandardResetLoop/Examples.lean
[obs]: ../../../../Silmaril/SSA/StandardResetLoop/Observation/Defs.lean
[obs-api]: ../../../../Silmaril/SSA/StandardResetLoop/Observation/Thms.lean
[test]: ../../../../Silmaril/SSA/StandardResetLoop/Invariant/Defs.lean
[premise]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Round.lean
[pure]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Deterministic.lean
[witness]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Witness.lean
[induction]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Invariant.lean
[absorb]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Absorption.lean
[renewal]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Renewal.lean
[square]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Square.lean
[link]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Link.lean
[sim]: ../../../../Silmaril/Proofs/SSA/StandardResetLoop/Simulation.lean
