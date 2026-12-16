# Nested flowcharts and C3

**Neel Krishnaswami** wrote *ssa-v2* and posed C3 in
`notes/lab-assertions.md` §6.4 at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and permission notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
and the [public port](../../../../docs/ssa/guides/ssa-krishnaswami.md).
The completeness proofs here are new Silmaril results. They leave
the source calculus and its five iteration rules unchanged.

## Result

For the [all-partial interpretation of C3](../Partial/Defs.lean),
**universal validity implies a control derivation at every model**.
Use the existing observation effect algebra, or any algebra satisfying
`PureEffects`. Inputs and exits in this reading of C3 have the
assertion true. The two graphs may use different loop structures,
record shapes internally, pure tests and unit actions. The common
input context and exit record are arbitrary. Region axioms are disabled.

The reason this result coexists with the
[negative results for enabled actions](../README.md#varying-actions-and-tests)
is universal **safety**. The class here includes an interpretation
where all unit actions fault. The earlier
[`Partial.valid_iff` and `Partial.C3_iff_pure`](../Partial/Thms.lean)
show that only silent behavior can be reachable and that unreachable
instructions can be removed by the control rules. The new theorem
solves the pure side of that reduction directly.

## Public API

Open `Silmaril.SSA.AssertionFlowcharts.Nested`.
Import [Thms](Thms.lean) for abstract effects or [Effects](Effects.lean)
for the specialization. These are judgements and terms of
`SSA.Ref` from the pinned port.

| Declaration | Scope |
| --- | --- |
| `pureC3At`, `C3` | The exact propositions in the reduction, given `PureEffects` at the target interpretation. |
| `observation_pure`, `observation_C3` | Discharge the effect hypotheses for [`SpawnLaws.observationEffects`](../../SpawnLaws/ReadLoop/Defs.lean) in every model. |
| `realize_pure`, `leaf`, `leaf_lab` | An action-free real term realizes to pure refined syntax. Its tree is a return or bottom. |
| `valid_iff` | At unrestricted exits, framed validity for two pure regions is exactly equality of their trees at environments satisfying the input assertion for some owned state. |
| `of_den_eq`, `complete`, `complete_lab` | Derive region or label equations in a single model at arbitrary input assertions and unrestricted exits. No assumption that the terms have already been typed. |
| `control_iff` | Region completeness and soundness together, under the additional hypotheses of the port's `Der.sound`. |
| `silent_complete` | Real regions may contain instructions of any arity if both trees are silent on the asserted domain. |
| `typed_reg`, `typed_lab` | Derive partial typings with arbitrary exit assertions and identity effects from the postcondition on actual returns. |

Each equation has a pinned `Der` witness with a
[`ControlEq` certificate](../../AssertionCompleteness/Targets/Rules.lean).
The example below also shows how to extract the judgement alone.

## Hypotheses and limits

* [`PureEffects`](Defs.lean) requires `fx one = Fx.one` (read-only,
  deterministic and nonblocking), `wk one = one`, and
  `le P (join one one) one` for every input assertion. These are
  sufficient laws. The [bare port interface](../../Krishnaswami/Ref/Judge/Defs.lean)
  contains only the implications used for soundness. [Checks](Checks.lean)
  exhibits an algebra failing the first law. Failure of a law alone
  does **not** refute completeness for that algebra. The statement
  quantified over every bare `EffAlg` is left open.
* The pinned assertions admit arbitrary equivariant predicates,
  including semantic return and accessibility predicates. This is
  relative completeness with a semantic assertion language. The proof
  gives no termination test or effective proof search.
* The equality theorems allow arbitrary preconditions in a fixed
  model but use unrestricted exit assertions. The source conjecture
  has several readings. The result does not extend the all-partial
  claim to model-dependent input assumptions, reachable changing
  actions, concurrent code, or a restricted assertion syntax.

## Why nesting works

The source correspondence is `lean/SSA/Lab/{Syntax,SubstLemmas}.lean`
for real terms, `lean/SSA/Tree/Dagger.lean` for iteration, and
`lean/SSA/Ref/{Term,Subst,Judge,Sound}.lean` for refined terms,
equations and their typing premises.

1. [Typing](../../../Proofs/SSA/AssertionFlowcharts/Nested/Typing.lean)
   constructs the partial typings needed by the equation rules.
   At a fix, the contract of the entire loop is an invariant on
   recursive edges, by one unfolding.
2. [Induction](../../../Proofs/SSA/AssertionFlowcharts/Nested/Induction.lean)
   substitutes a continuation that ignores every exit argument.
   A returning pure prefix can be removed before that continuation.
   A silently diverging prefix can be removed if the continuation
   is itself a silent back edge. The induction counts syntax
   constructors so it also applies under a fresh variable.
3. An outer round can return to the loop, exit, or diverge internally.
   On [accessible recursive inputs](../../../Proofs/SSA/AssertionFlowcharts/Nested/Variant.lean),
   the ghost variant stores the environment and current argument.
   Its relation is well founded even if the last round diverges
   internally. [Guarded uniqueness](../../../Proofs/SSA/AssertionFlowcharts/Nested/Unique.lean)
   applies there. On the complement every round returns to another
   inaccessible input. A total deterministic map to unit gives
   the [simulation](../../../Proofs/SSA/AssertionFlowcharts/Nested/Simulation.lean).
   [Fix](../../../Proofs/SSA/AssertionFlowcharts/Nested/Fix.lean)
   combines the two cases at each record leaf using arrow eta and
   disjunction on regions.
4. [Exit](../../../Proofs/SSA/AssertionFlowcharts/Nested/Exit.lean)
   rewires only reachable exits.
   [Complete](../../../Proofs/SSA/AssertionFlowcharts/Nested/Complete.lean)
   splits by divergence or common exit leaf and existentially binds
   the returned value. This gives a finite derivation without
   enumerating values, flattening loops or adding extensionality.

## Reproduce

[Example](Example.lean) and [Checks](Checks.lean) compare a nested
two-block graph with a direct case. The left tag takes the second
exit. The right tag takes a recursive edge to a block with an
infinite inner loop. Both outcomes and the derivation are checked.

Save the following as `/tmp/PublicNested.lean` and run from the
repository root with the pinned toolchain.

```sh
lake build --wfail +Silmaril.SSA.AssertionFlowcharts.Nested.Checks
lake env lean -DwarningAsError=true /tmp/PublicNested.lean
```

```lean
module

public import Silmaril.SSA.AssertionFlowcharts.Nested.Checks

open SSA SSA.Ref Silmaril.SSA Silmaril.SSA.AssertionCompleteness
open Silmaril.SSA.AssertionFlowcharts

variable {S : SSA.Sig} (i : Interpretation S) (sp : Specs i.model)

example : (Partial.language S).C3 i sp (SpawnLaws.observationEffects i.model) :=
  Nested.observation_C3 i sp

example : Der sp (SpawnLaws.observationEffects i.model)
    (.eqReg (Pointers.unrestricted i.model _ _)
      (realize i.model (Nested.Example.nested S))
      (realize i.model (Nested.Example.direct S)) .top) :=
  (Nested.Example.control i.model sp (Nested.observation_pure _)).choose
```
