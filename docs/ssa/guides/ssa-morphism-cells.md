# Is the standard heap typical for Neel Krishnaswami’s C1?

**No, when points-to can vary as in §5.1.** Two local models on the
same countable names, data and finite heaps disagree on an equation
between pure jumps. Both satisfy all thirteen heap schemas with
the endpoint typings required by §4.1.

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md)
posed C1 in *ssa-v2*, `notes/lab-assertions.md` §6.4, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. He authored the
sequential rules, nominal outcomes and standard model. The
[reserved-cell interpretation](../ssa-heap-typicality.md) and the
[standard sequential equation table](../../../Silmaril/SSA/RuleCorrespondence/HeapRules.lean)
are earlier Silmaril work. The validation of the alternative
interpretation against the same schemas and the resulting
model-class theorem are new. The port, including its empty sequential
`Std.specs.ax`, is unchanged.

## A common equation

Call a state covered if it satisfies

```text
emp ∨ ∃ l : Loc. ∃ v : Val. (l ↦ v) ∗ ⊤
```

Every standard heap is covered. In the alternative interpretation,
the physical representation of a logical number n is n + 1. Pointers
retain their representation. Singletons storing the physical number
zero exist in both models. In the alternative they contain no
logical cell. The interpretation of the **pure numeral** zero is
identical in both models.

Take a Boolean input x, represented as a sum of two units. The
precondition admits left unconditionally and right if the heap is
uncovered. Compare returning x with returning left. The exit
assertion is true. In the standard model only left is admitted.
In the other model, right on the singleton storing zero gives
distinct results even with the empty frame. The precondition is
satisfiable in both models. Both endpoints have independent total
derivations at the designated grade of **any** effect algebra.
No action, ghost instruction or loop occurs in either program.

In [`Silmaril.SSA.MorphismCompleteness.CellRules`](../../../Silmaril/SSA/MorphismCompleteness/CellTypicality.lean),
`tag_separation` proves this difference using
[`Entailments.probe_iff`](../../../Silmaril/SSA/MorphismCompleteness/Typicality.lean).
`not_typical` negates the existing `Language.Typical` on the entire
`LocalHeap ℕ` class. It uses the earlier equivalent test with a
value input and zero. `not_typical_in` works in any larger family
of `Allocation.World` containing both interpretations with this
common language. The comparison is semantic. An entailment true
in the standard model alone is not a valid oracle answer for the
entire class.

## Which models and equations?

[`LocalHeap`](../../../Silmaril/SSA/MorphismCompleteness/CellModels.lean)
fixes the original signature, pure interpretation, scheduler and
separation algebra. The predicate and the four heap operations may
vary. `contracts` computes the **same** specifications from the
chosen predicate. `ordinary` and `alternative` prove membership.
The construction works at any infinite name type with decidable
equality. The separation uses ℕ.

| Requirement in §5.1 | Evidence |
| --- | --- |
| W1, W2, I0, I1 | `Heap.w1`, `Std.w2`, `Lawful.enabled`, `values` on all pure terms |
| I2 | `standard_contracts`, `reserved_contracts`, `Lawful.specified` with arbitrary disjoint frames |
| I3 | `commute` for all separately specified actions, over arbitrary state spaces satisfying its hypotheses |
| I4 | `standard_iff`, `ReservedHeap.agree`, `ReservedHeap.valid`, `Lawful.equations` |
| I5 | `LocalHeap.havoc_past`, `LocalHeap.commute_havoc`, `ReservedHeap.domain`, `Lawful.noPrivate` |
| I6, I7, I8 | `Lawful.readOnly`, `deterministic`, `allocFresh`, `noInvent` |
| I9 | `Lawful.localActions` on the common specifications |

The class includes sufficient hypotheses for I3 and I5. Locality
is optional in §5.1. For exchange with havoc a successful action
must reflect compatibility with a separate resource. Retaining the
physical domain suffices. Free is excluded from that exchange and
included in havoc-past. No claim that these hypotheses are necessary
is used in the counterexample.

The [schema constructors](../../../Silmaril/SSA/MorphismCompleteness/CellRules.lean)
correspond to the source as follows.

* §4.7 gives `read`, `writeSame`, `writeWrite`, `writeFree`,
  `allocWrite`, `allocFree` and, separately, `commute`.
* §4.8 gives `allocNew`, `freeExhale`, `writeRefill`,
  `readObserve`, `writeHavoc`, `havocWrite` and `havocFree`.

`standard_iff` proves both directions of the comparison with
`SSA.RuleCorrespondence.HeapRule`. The equation table takes
**semantic** partial typings of both endpoints at the stated
stoup. Precision of removal and functionality of observation hold
globally. [`LocalHeap.sound`](../../../Silmaril/SSA/MorphismCompleteness/CellInstances.lean)
validates use of this table in original derivations with substitution
and framing. Agreement covers every frame, all nominal exits and
possible divergence.

## Why the typing premises matter

The alternative read decodes the physical contents. It can read a
reserved zero, where observing a logical cell faults (`raw_read`).
Thus the four instance axioms cannot be read here as raw step
identities at arbitrary untyped inputs. For a safe observation or
exhale the initial heap necessarily contains the represented cell.
A write or free then has exactly the specified effect. A havoc can
refill with private pointer names. Its choices disappear before a
continuation whose outcomes depend only on the remainder. Allocation
and `new` can use the same representative fresh for the environment
and the entire framed heap.

The counterexample concerns the typed rule reading of §§4.1 and 5.1,
the standard value theory and the listed region equations. Additional
signature axioms, an exhaustion axiom for logical cells or a language
unable to express this precondition can change the question. With
points-to fixed to the original singleton predicate on finite heaps,
[`SSA.HeapTypicality.typical`](../../../Silmaril/SSA/HeapTypicality/Thms.lean)
gives a positive answer. [C1 completeness](ssa-morphism-models.md)
has a different counterexample and different proof-table hypotheses.
In particular, the semantic typings in this table do **not** assert
derivability of those typings or the allocation exception bound.

## Reproduce

```sh
M=Silmaril.SSA.MorphismCompleteness.CellTypicality
lake build --wfail "+$M"
make check CHECK_TARGETS="+$M"
lake env leanchecker --fresh "$M"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
```

```lean
module
import Silmaril.SSA.MorphismCompleteness.CellTypicality

open SSA SSA.Ref Silmaril.SSA.MorphismCompleteness
open CellRules

example : ¬ (language (LocalHeap.world (N := ℕ))).Typical (ordinary ℕ) :=
  not_typical

example (H : LocalHeap ℕ) (E : EffAlg H.impl.model) (b : Bool) :
    Der H.specs E (.reg .tot (.arr (Entailments.Tag Std.sig) .top .one)
      (Silmaril.SSA.AssertionCompleteness.realize H.impl.model (Entailments.jump Std.sig [] b))
      (Entailments.probe .top (covered H.world)) E.one) :=
  Entailments.typed H.specs E .top (covered H.world) b

#check raw_read (Γ := [.base .loc]) (N := ℕ) (.var .z) ((), 0)
#print axioms reserved_lawful
#print axioms tag_separation
#print axioms not_typical
```
