# Where could the record equations fail?

**Neel Krishnaswami**, *ssa-v2*, [source notice](../../../NOTICES/KrishnaswamiSSA/README.md),
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The question is derivability in his original [123-rule calculus](../Krishnaswami/Ref/Sound/Defs.lean)
of the final equations in base §4.11 and theory and proof §1.9. Section 4.1
requires both endpoint typings. [BaseRuleRepair](../BaseRuleRepair/README.md#equality-at-a-meet-or-an-existential-record)
explains why the proposed jump under a new binder can fail.

These new results constrain **all** separation models of the pinned rules.
They do not exhibit a counterexample. They use the pinned equivariant
assertions, arbitrary action contracts and `EffectSubst E` (in particular
`heapSubst` for the standard grades). There is no restriction on replacement,
read-only invariance, record depth or the support of an entry argument.

## Two tests for a proposed separation

1. **Fix the context, stoup and two labels.** A meet counterexample exists
   exactly when an existential counterexample exists with witness sort
   `unit + unit`. All four premise typings of the meet, both typings of the
   existential premise and both typings of either failed conclusion are
   included in [`failure_iff`](Thms.lean). The reduction preserves the
   record shape and programs. It makes no claim that an arbitrary
   existential witness sort reduces to two values.
2. **Fix one environment, entry and argument.** In the union of its two
   input domains, join two heaps by an edge if adding a frame to each
   can give the same whole. A meet failure requires a path from an input
   exclusive to one domain to an input exclusive to the other. This must
   happen for at least one such fixed triple. A path alone does not imply
   failure. For instance, the empty heap and any singleton have an edge,
   yet identical typed labels satisfy the equation by reflexivity.

| [Public API](Thms.lean) | Scope |
| --- | --- |
| `meet_failure_requires_crossing`, `no_crossing` | The path test, proved by deriving the final equation when the test fails. |
| `split_iff` | Absence of a path exactly characterizes covers by two refined assertions whose framed domains are disjoint. |
| `different_contents` | Two domains promising distinct values at one address cannot cross, even with arbitrary additional cells. |
| `tag_failure`, `failure_iff` | Construct the binary witness and specialize it back to two records. |
| `ex_failure_requires_crossing` | For any witness sort, if two pure terms cover the existential input domain, failure forces a crossing between their domains. |

## Why the tests hold

[Components](../../Proofs/SSA/RecordObstruction/Components.lean) assigns
each connected component reaching the exclusive left domain to the left
premise. Without a crossing, all remaining inputs can use the right premise.
The partition is equivariant. Disjointness even after framing makes
[observing the branch](../../Proofs/SSA/RecordObstruction/Route.lean)
functional. [Cut](../../Proofs/SSA/RecordObstruction/Cut.lean) dispatches
to one of two stoup projections. On a duplicated stoup this dispatcher
is provably the identity. Stoup β and congruence thus combine the two
label equations **outside** the entry binder.

[Tag](../../Proofs/SSA/RecordObstruction/Tag.lean) adds a name-free witness
and restricts each premise to its own tag. There can be no crossing
at a fixed tag. Hiding the tag gives the original meet domain.
[Slice](../../Proofs/SSA/RecordObstruction/Slice.lean) substitutes each
injection for an arbitrary binary witness. Both substitutions preserve
the environment's support, so they preserve even nested replacement.

For the [valid weakened allocation contract](../BaseStructure/Weakening/Thms.lean),
redirecting to a location variable already in scope cannot give a semantic
separation. At a meet, either premise covers the tested input. Under an
existential, the same variable is available one binder deeper and
redirection commutes with weakening. [Public clients](Examples.lean) check
both conclusions using the semantic record laws. Redirecting to the *new*
entry variable would test the intermediate jump.

```sh
root=Silmaril.SSA.RecordObstruction.Examples
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
