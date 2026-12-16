# Unit instructions and loops in the powerset calculus

**[Neel Krishnaswami][notice]** posed C3 in *ssa-v2*,
`lab-assertions-powerset.md` §7.4, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
**The control rules are incomplete for the specified instructions of §6.**
This holds even in a class where every unit action occurs in some model.
If every action can occur with the **same input and exit predicates**, there
is a positive result for pointwise derivability. The proofs below are new
Silmaril work. See [C0–4][prior] and the [model comparison][models] for the
earlier results.

## What varies?

C3 asks about the rules of §4.6 with structural rules and congruence,
including simulation by any typed label term. It restricts the instructions
used by the regions to type `1 → 1`. By §§1.1 and 6.2, a signature gives
each instruction a ghost sort and pre/post formulas. Interpretations assign
sets to sorts, fix the four heap operations and satisfy I1–4. A fixed sort
**symbol** need not denote one fixed set across models. At §6.5 an equation
requires two frame-preserving triples as well as agreement on every
extension of the input. Two faults cannot establish the triples.

Section 1.3 offers fixed assertion syntax or all predicates in a model.
C2 and C4 explicitly grant valid entailments. C3 supplies neither a
uniform predicate oracle across interpretations nor a separate semantics
for tests. Its reference to `lab-assertions-ideas.md` §6.7 motivates
flowcharts with guards. Section 6 permits faulting instructions and imposes the safety
clauses. The following comparisons use the original λ_lab terms.

| Class and guard | Result and public API |
|---|---|
| One specification, all its implementations | [`UnitAction.repeat_eq`, `not_proves`][unit] give the earlier empty-to-empty example. [`Guard.proves_iff`, `finite_iff`][guard] include all four heap operations in the ambient syntax. |
| One formula, all interpretations of a ghost sort | [`Guard.counterexample`, `valid_empty`, `entry_keep`][guard] refute completeness even though every action is admitted somewhere. |
| Arbitrary specifications and implementations, a guard built from the specification | [`Guard.equivalent`, `finite_typings`][guard] give validity and both finite typings. The preceding counterexample belongs to this class too. |
| Fixed pure structure and endpoint predicates, freely varying implementations | [`universal_iff_probe`, `universal_proves`, `complete`][free] give a single semantic test and pointwise control derivations. [`varying_iff`, `varying_proves`][vary] allow arbitrary valid contracts and ghost sets. |

## Why changing the guard matters

Add one unit instruction to the [ordinary heap signature][spec]. For each
ghost of sort `G` require `emp` before and after the call. Compare one call
with two at input `∃ α : G. emp` and exit `emp`. With an empty sort I2
admits every action and the input is empty. With an inhabited sort the input
is `emp`. Framing then forces each whole heap to be returned unchanged or
to have no returns. Repetition has exactly the same behaviour. The identity
implementation witnesses validity with returns. For an arbitrary contract
`K` the more general guard is
`emp ∧ ∃ α. Pre(α) ∧ (Post(α, ()) −∗ emp)`. [`entry_iff`][guard]
calculates its meaning without inspecting the implementation.

Given one location and one value, the control equation for the `G` family
is derivable **iff the sort is empty**, both pointwise and in the
[finite calculus][finite] with effectful simulation. By the
[weakening theorem][up], any proof would survive weakening contracts
by an arbitrary spare part. Adding one particular cell passes that test.
A second insertion has no returns. The test leaves the four built-ins
unchanged and is used only to rule out proofs. It is outside the original
contract when the sort is inhabited. The [heap laws][heap] and [independence][rules]
hold for the fixed implementations with infinite locations. C3 needs no
extra equations about the added symbol. `Guard.separates` also allows
schema leaves if the transported instances hold under the insertion test.
Neither result allows computation extensionality (§5.4).

## Why freely varying actions force silent control

Keep pure inputs, exit values, heaps and both predicate extensions fixed.
Let `F` contain every effect symbol used by either endpoint. Outside `F`
keep the implementation fixed. [`probe`][defs] faults on every call in
`F`. Its validity for fixed contracts is equivalent to I2 and **empty**
preconditions on those symbols. If contracts may vary, a unit ghost and
false precondition admit every action. [`inputs_bijective` and
`run_interpret`][vary] justify comparing exactly the same inputs when
contracts change. No extra independence or region axiom may exclude the
probe in this argument.

On a nonempty input, safety rules out a first effect. [`normalizes`][free]
derives either an immediate exit with unchanged heap or a silent loop.
The [proof][classification] threads arbitrary exit continuations through
nested fixes. Remaining loop states must step silently back into the same
set. Every finite approximation is empty. [Simulation][simulation] maps
these states into an empty record by a diverging label term. This needs
neither a finite state space nor uniqueness of fixed points. Agreement
at one owned heap identifies the two normal forms.

This positive theorem uses [`Spec.Proves`][pointwise], a derivation at
each immutable input with full predicates. It gives no single finite
derivation uniform in varying data interpretations or restricted assertion
syntax. It also leaves out classes of total actions or primitive tests that
exclude the fault interpretation. The negative result already rules out
even a family of separate proofs at the varying guard.

## Reproduce

[Public clients][client] check unit-only endpoints, unreachable calls in a
loop, the varying guard and the failure of validity when that guard is
frozen. From the repository root run

```sh
make check CHECK_TARGETS="+Silmaril.SSA.PowersetFlowcharts.Examples"
lake env leanchecker --fresh Silmaril.SSA.PowersetFlowcharts.Examples
```

Save the following as `Flowcharts.lean` and run
`lake env lean -DwarningAsError=true Flowcharts.lean`.

```lean
import Silmaril.SSA.PowersetFlowcharts.Contracts.Thms
import Silmaril.SSA.PowersetFlowcharts.Guard.Thms

open Silmaril.SSA.PowersetFlowcharts

#print axioms Guard.counterexample
#print axioms Guard.finite_iff
#print axioms varying_proves
#check complete
#check unused_exits
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[prior]: transformers.md
[models]: ../coverage/models.md
[unit]: ../../../../../Silmaril/SSA/PowersetComparison/UnitAction/Thms.lean
[guard]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Guard/Thms.lean
[free]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Thms.lean
[vary]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Contracts/Thms.lean
[defs]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Defs.lean
[spec]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Guard/Defs.lean
[finite]: ../../../../../Silmaril/SSA/PowersetFrame/Thms.lean
[up]: ../../../../../Silmaril/SSA/PowersetComparison/Closure/Thms.lean
[heap]: ../../../../../Silmaril/SSA/AssertionPowerset/Heap/Thms.lean
[rules]: ../../../../../Silmaril/SSA/AssertionPowerset/HeapRules/Thms.lean
[classification]: ../../../../../Silmaril/Proofs/SSA/PowersetFlowcharts/Classify.lean
[simulation]: ../../../../../Silmaril/Proofs/SSA/PowersetFlowcharts/Sim.lean
[pointwise]: ../../../../../Silmaril/SSA/AssertionPowerset/Equations/Defs.lean
[client]: ../../../../../Silmaril/SSA/PowersetFlowcharts/Examples.lean
