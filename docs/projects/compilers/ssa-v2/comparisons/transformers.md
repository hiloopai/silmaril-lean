# Assertion transformers and the powerset calculus

**[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md)** wrote
the three designs below in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. Paths are relative to
`notes/`. Silmaril supplies the proofs, countermodels and presentations
linked here. The questions C0–C4 below belong to the **powerset** note.
See [resources](resources.md) for nominal heaps and ghost steps.

## Earlier designs

| Source | Comparison |
|---|---|
| *λ_lab with assertions, ideas*, `lab-assertions-ideas.md` §§1–4 | [`local_iff`, `raw_iInter`, `framed_iff`][ideas] distinguish testing the precondition from testing all its extensions. Allocation followed by free with an escaping address refutes framing of the first equation. A guard characterizes agreement. Endpoint safety is an additional obligation. |
| Ideas §§5–7 | [`spec_stable` and `flip_not_stable`][ideas] delimit reuse of an earlier result. Ownership alone permits a call to change the cell. [Promotion][ideas] handles strictly local calls and nonescaping cells through back edges, comparing faults and finite returns. Broader escape criteria and infinite traces remain research. A–D use different model classes and rules, including a bare-input oracle for D. |
| *Answers in a dominance*, `lab-sigma.md` §§1–8 | [`covers_iff_represents`, `internal_representation` and `kleisli_iff_extension`][sigma] separate external, internal and coherent stagewise tests. Observable output equality matters. `tagged_wp` retains errors. `iterate_induction` uses finite reachability. Effective tests need joint semidecidability and cover preservation. Unrestricted countable unions and heap wand need not stay semidecidable. Other assertion languages and observations remain open. |

## λ_lab with assertions, the calculus, powerset version

In `lab-assertions-powerset.md`, a reachable fault masks all returns.
There is no independent divergence flag. Allocation ranges over vacant,
observable addresses. Only partial correctness is at issue.

| Source | Correspondence and qualifications |
|---|---|
| §§1–3, 5.1–2, 5.5. Erasure, ghosts, preconditions | [`Spec.Der`, `der_iff`, `op_inversion`, `typed_ssubst_iff`][powerset] use the original λ_lab syntax, including records of exits. Assertions are arbitrary predicates. Contract ghosts and parameters of covers can be arbitrary small types. Ghosts are chosen **before** the call returns. `run_eq_erased` forgets the contract. In a fix, one indexed family types every recursive call. |
| §§3–4, 7.1, 7.3. Structural, congruence and fix rules | [`Spec.EqDer`, `proves_lab`, `eq_remove_frame`, `eq_union`, `proves_sound`][powerset] include pointwise pure specialization, intermediate typings, invariant simulation and schemas at footprints. With fixed values and all predicates, covers subsume disjunction, false and existential elimination. This does not construct one finitary derivation with restricted logical terms. Reflection to the unrefined theory fails even in two different fragments (`sim_not_conservative`, `rewrite_not_conservative`). |
| §§4.7–8, 6–7 (M1–8) | [`seq_bot_iff`, `strongElgot`, `iter_eq_dagger`, `equal_simulation`][powerset] cover bind and least iteration. The simulation must be safe. `derive_law` transfers either typing for the concrete heap rules. Abstract exchange can lose typability through a result-dependent ghost. [Region exchange][exchange] allows loops and pairwise independent instructions. Allocation cannot cross free. |
| §§5.3, 8. Optional ghost code | The core syntax has no special ghost constructors. [`Logical.guess`][ghostdef] is a label using two ordinary instructions. [`represents`, `test_rule`, `typed`][ghost] realize and type a state-preserving relation. Saturating the test by arbitrary extensions gives assume with the same possibility predicate (`possible_up`). [`assume_cannot_acquire`, `assume_write_dependent`, `inhale_loses_identity`][powerset] distinguish a whole-heap test from transfer of resources. |

## Completeness, §§5.4, 7.4

Import [`Silmaril.SSA.PowersetComparison.Thms`][api]. The new names
below are relative to `Silmaril.SSA.PowersetComparison`.

| Question | Result |
|---|---|
| C0. Effective enumeration | **Impossible** for any class containing the numeric finite-heap interpretation. [`Pure.compare`][pure] relates nested pure loops across both semantics, allowing a noninjective map on data. [`Enumeration.template`, `not_enumerable`][enum] reuse [one template][template] over three pure symbols. Equality to a silent back edge recognizes nonhalting, for the singleton class and even when all data vary. The equation uses neither arithmetic assumptions nor refined predicates. |
| C1. Abstract class | **Guarded presentation.** [`Guarded.equivalent_iff`, `abstract_complete`, `sound`][guard] use the guard on all extensions of the precondition in the direct translation. With both triples this recovers the framed equation. The [abstract model][abstract] fixes the pure and assertion interpretations and uses guarded indexed combinators with pure uniformity. Completeness here is for that deduction system. Equivalence to the unextended §4 proof rules is unproved. |
| C2. Loop-free programs over the four heap instructions with fixed data | **False** without extensionality. [`Bit.counterexample`][bit] separates semantic equivalence from derivability even allowing arbitrary intermediate loops, the six heap schemas, exchange, simulation, full predicate covers and framing. Both programs allocate and free a temporary, returning its address class or the opposite bit. Both classes are infinite. Every finite frame leaves both results available. |
| C3. Control rules under all interpretations of unit actions | **False with specified actions.** [`UnitAction.typed`, `equivalent`, `not_proves`][unit] compare one call with two. Every implementation of the fixed empty-to-empty contract preserves each whole heap or yields no return. The equation has no proof even by effectful simulation with arbitrary intermediate fixes. This example uses no data, tests, extensionality or extra signature equations. It leaves the question for freely varying actions with no common preservation contract separate. |
| C4. Extensionality and valid entailments | **Conditional.** [`complete_iff_typing`, `missing_contract`, `complete_with_heap_rules`][powerset] show that endpoint typing completeness is essential. It holds for the four operations with infinite locations and all predicates. Extensionality proves the pair in C2. |

The two nonderivability proofs test different invariants of the rules.

* [`change_model`][transport] keeps the pure operations, contracts and
  schema instances. [`every_supply`][reserve] shows that every infinite
  subset of addresses validates all the heap schemas. One class alone
  separates the programs in C2.
* [`equal_up`][closure] allows spare resources on both sides of every
  contract, provided the signature equations still hold. In C3 an
  action that inserts a cell at a fixed address then satisfies the
  weakened contract. Its second call has no returns. It is used only
  to test derivability.

[Public client][client]

```sh
make check CHECK_TARGETS="+Silmaril.SSA.PowersetComparison.Thms +Silmaril.SSA.PowersetComparison.Tests"
lake env leanchecker --fresh Silmaril.SSA.PowersetComparison.Thms
```

[api]: ../../../../../Silmaril/SSA/PowersetComparison/Thms.lean
[client]: ../../../../../Silmaril/SSA/PowersetComparison/Tests.lean
[pure]: ../../../../../Silmaril/SSA/PowersetComparison/Pure/Thms.lean
[ghostdef]: ../../../../../Silmaril/SSA/PowersetComparison/Ghost/Defs.lean
[ghost]: ../../../../../Silmaril/SSA/PowersetComparison/Ghost/Thms.lean
[enum]: ../../../../../Silmaril/SSA/PowersetComparison/Enumeration/Thms.lean
[guard]: ../../../../../Silmaril/SSA/PowersetComparison/Guarded/Thms.lean
[bit]: ../../../../../Silmaril/SSA/PowersetComparison/Limits/Thms.lean
[unit]: ../../../../../Silmaril/SSA/PowersetComparison/UnitAction/Thms.lean
[closure]: ../../../../../Silmaril/SSA/PowersetComparison/Closure/Thms.lean
[transport]: ../../../../../Silmaril/SSA/PowersetComparison/Transport/Thms.lean
[reserve]: ../../../../../Silmaril/SSA/PowersetComparison/Reserve/Thms.lean
[template]: ../../../../../Silmaril/SSA/AssertionCompleteness/Schema/Thms.lean
[abstract]: ../../../../../Silmaril/SSA/AssertionIdeas/Abstract/Defs.lean
[ideas]: ../../../../../Silmaril/SSA/AssertionIdeas/README.md
[powerset]: ../../../../../Silmaril/SSA/AssertionPowerset.md
[exchange]: ../../../../../Silmaril/SSA/RegionExchange.md
[sigma]: ../../../../../Silmaril/SSA/AssertionSigma/README.md
