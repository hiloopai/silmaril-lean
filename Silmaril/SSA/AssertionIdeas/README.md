# Neel Krishnaswami’s original assertion semantics for λ_lab

**Neel Krishnaswami** wrote *λ_lab with assertions, ideas: types as heap
predicates, and equality relative to a precondition*, in *ssa-v2*,
`notes/lab-assertions-ideas.md` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`be328cd269eadeacdce4275e095c51afe05c7f0c7e4adc0428d42cd8326eecad`.
See the [permission and provenance notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The model, proposed rules, questions and §4.4 example are his.
The proofs, corrected hypotheses and predecessor example here are new.
They leave the pinned development unchanged.

## Which heaps are compared?

The original equation at `P` tests the heaps **in** `P`. It also requires
both sides to be safe there and to satisfy the exit assertions. This
distinction from the [later powerset calculus](../AssertionPowerset.md)
matters for programs whose result depends on fresh address choice.

Use the existing `AssertionPowerset` interpreter, heap, `Beh`, `raw`,
`Spec.Der` and `Ghost.guard`. Krishnaswami’s `SSA.LTm` retains every
region and label constructor. A refinement is a family of heap predicates
over immutable environments and incoming arguments. The postcondition
is indexed by the exit tag and value. The only observations are a
catastrophic fault or a set of results paired with final heaps. An empty
set has no terminating results. Divergence alongside returns is invisible.

The new names below are relative to `Silmaril.SSA.AssertionIdeas`.

| Note | Public API | Result |
| --- | --- | --- |
| §§1–3 | [`local_iff`, `raw_iInter`](Thms.lean), [`specs_valid`, `run_local`, `typed_sound`](Language/Thms.lean) | Locality as safety monotonicity and outcome inclusion is equivalent to agreement of bare and framed weakest preconditions for **every** postcondition. All λ_lab terms inherit locality from their primitives. Saturating the contracts and erasing them again avoids assuming declared specifications are complete. |
| §§4.1–2 | [`Equation`, `Relative`](Defs.lean), `Equation.seq` | Only reached intermediate exits need to agree. `framed_iff` identifies the later equation with validity of the original one under every assertion frame. `Equation.exact` justifies framing when both sides are strictly local on the precondition. |
| §§4.3, 6.4 | [`equation_iff_guard`, `typing_iff_guard`, `typing_iff_report`, `local_guard_iff`](Guards.lean) | Corrected guard reductions and the exact condition for locality of an assume followed by return. |
| §4.4 | [`Allocation.temporary_eq_any`, `temporary_ne_any`, `choose_exact`](Allocation/Thms.lean) | Allocating, freeing and returning the location agrees with arbitrary choice at the empty heap. A single allocated address separates them, for every exit assertion. |
| §6.6, Target B | [`Allocation.straight`, `original`, `distinguishes`, `incomplete`, `separates_B_D`](Allocation/Thms.lean) | A counterexample with genuine loop-free heap regions, without an abstract choice instruction. |
| §6.8, Target D | [`typed_iff_raw`, `targetD`, `heap_complete`](Language/Thms.lean) | Relative completeness with a full predicate oracle and the original unframed extensionality test. |

## Corrections and scope

- Equality after guarding the entry omits both typings. Adding either
  typing suffices. Guarding the exits omits safety. `fault_passes_guard`
  shows the problem. `report` observes a final fault as an error exit
  guarded by false. It does not change sequencing to accumulate errors.
- Strict locality is sufficient for equation framing. A restriction on
  the **final** domain alone misses allocation followed by free. Even an
  abstract operation that leaves every returned heap unchanged may filter
  its results according to the frame.
- For Target B take natural-number addresses and a pure predecessor.
  Both [regions](Allocation/Defs.lean) allocate and free. One returns
  the address, the other its predecessor. Both ranges at the empty heap
  are all natural numbers. With address 5 occupied only the second can
  return 5, by choosing 6. The equation is underivable even with every
  frame-sound schema and the powerset calculus’s framed Ext rule.
  This negative result concerns that precise algebraic presentation.
  It does not rule out extra unframed rules or a nominal semantics.
- [`Derives`](Language/Defs.lean) includes the algebraic calculus and
  a separate Ext rule. Its premises test the calculated requirements
  for complements of individual result/heap pairs, restricted to the
  original precondition. Primitive specifications must be valid and
  cover every true bare postcondition by a ghost and a local frame.
  The four actual heap rules discharge both hypotheses with infinite
  locations. All predicates, including heap ghosts and greatest loop
  invariants, are available. This is relative completeness, with no
  effective oracle or finitary expressibility claim.

## Related results

The [powerset guide](../AssertionPowerset.md) covers the strong Elgot
monad expected in §§1 and 7, the heap equations of §§5.1–5.5 and
commutation with the allocation/free restrictions. The
[completeness guide](../AssertionCompleteness/README.md) gives the
non-enumerability reductions for §§6.2–6.3. The
[flowchart guide](../AssertionFlowcharts/README.md) describes the
separate C3 result for a common framed specification. These judgments
and model classes must be distinguished from the bare equation.

Krishnaswami credits [Calcagno, O’Hearn and Yang (2007)](https://doi.org/10.1109/LICS.2007.30)
for local action and [Cook (1978)](https://doi.org/10.1137/0207005)
for relative completeness. His §6 also discusses Plotkin and Power,
Staton, Luckham, Park and Paterson, Kozen and Smith, Smolka and coauthors,
and Bloom and Ésik. No third-party paper or proof is bundled here.

## Check

With the pinned dependencies, run from the repository root in Bash.

```sh
m=Silmaril.SSA.AssertionIdeas.Allocation.Thms
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
