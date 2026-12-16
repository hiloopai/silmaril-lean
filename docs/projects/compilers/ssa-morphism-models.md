# A common equation for Neel Krishnaswami’s C1

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) asks
about **completeness** and **typicality** in *ssa-v2*,
`notes/lab-assertions.md` §6.4. The source pin is
`80df7eaef18731316a51ccf036a32b6eb662b033`. These are new Silmaril
proofs over the unchanged port.

## Completeness

**Negative for the pinned rules, even across varying heap models.**
One closed real equation is valid in every member of the class below.
Even the full semantic entailment oracle at the standard model cannot
derive it there. Requiring one proof for the entire class cannot help
if such a proof must specialize to a standard derivation.

[The class](../../../Silmaril/SSA/MorphismCompleteness/Allocation.lean)
keeps the signature `Std.sig`. A `World` supplies an interpretation,
an equivariant points-to predicate and the following laws.

* The machine is equivariant and invents no names. The nominal
  separation algebra satisfies W1.
* Locations have nonempty support, disjoint for distinct locations.
  In §5.1 locations are atoms, which have singleton support.
* Allocation satisfies the framed specification
  `{emp} alloc(v) {x. x ↦ v}` with fresh result, in the sense of
  `Ref.Spec.Valid True` (I0, I2, freshness from I7).

The state space, points-to predicate, data and actions can vary.
This is a **larger** class than one imposing W2 and all remaining
laws of §5.1 as well. The equation uses no assumptions about the
other actions, pointer injectivity or functionality of points-to.
`not_C1` takes any further restriction on the class and a proof of
standard membership. This separates two operations that have
different consequences. Restricting the models preserves this
validity. Enlarging the proof table requires a check on its entries.

### The equation and the assertion

Use the two [real allocation programs](../../../Silmaril/SSA/AllocationFreshness/Defs.lean).
Both allocate a cell holding zero. One returns its address directly,
the other jumps through an identity label. The precondition is true.
Write `R(y,z)` for `y ↦ ptr(z) * ⊤`. The exit at result `x` is

```text
(x ↦ 0) * ¬ ∃ y. y ≠ x ∧ R(y,x) ∧ ¬ ∃ z. R(y,z) ∧ z ≠ x
```

This **same formula** works throughout the class. It uses the
connectives of §1.2, two ordinary bound locations and points-to.
There is no assertion about the model, machine or derivation. In
the remainder, a distinct location may not single out the returned
address as its unique pointer target. Multiple targets are allowed.

[Universality](../../../Silmaril/SSA/MorphismCompleteness/Universality.lean)
gives the following proof.

1. `remainder_iff` interprets the formula as exclusion of a singleton.
   If the target is unique, every permutation fixing the source
   location and remainder fixes the target. Its support is therefore
   contained in their joint support. `fresh_remainder` excludes this
   possibility for a new name.
2. `valid` applies the original allocation specification with **all**
   initial resources as frame. Reassociate the new cell with the
   owned part and leave the external frame untouched. This proves a
   stronger semantic triple. Both regions have the same tree.
3. `standard_targets` identifies the relation with ordinary lookup.
   `standard_post` implies the [unreferenced-address
   contract](../../../Silmaril/SSA/AllocationFreshness/README.md).
   Arbitrarily many dangling targets defeat a uniform bound.
4. `not_C1` negates the existing
   [`Language.C1`](../../../Silmaril/SSA/AssertionCompleteness/Targets/Defs.lean)
   at the standard member with `Std.specs` and any `EffAlg`.
   The small language includes the displayed contract. The obstruction
   persists in any richer language interpreting the same contract.

### Which rules?

The original sequential `Std.specs.ax` is empty. More generally
`not_provable` allows **any sound table with bounded substituted
entries** and the same allocation specification, even with the
[region extensionality rule](ssa-morphism-oracle.md) anywhere
in the derivation. By `typed_entries`, a sufficient check is
derivability of both endpoint typings for each entry, as presupposed
by §4.1. Alternatively `of_typed` already admits every sound region
equation rule applied with both such premises in the extended system.

This does not identify a raw table of all the prose axioms with
`Std.specs`, verify I3–I5 for every proposed model, or refute
completeness restricted to already derivably typed equations.
The proof uses the pinned program sorts and typing rules. Extending
the ghost sorts with whole heaps can change the typing obstruction.
No term model or uniform syntactic entailment calculus is assumed.

## Typicality

This is a separate direction. A universally valid equation cannot
separate the standard model from the class. For any common assertions
`P,Q`, [`Entailments.probe_iff`](../../../Silmaril/SSA/MorphismCompleteness/Typicality.lean)
reduces the entailment `P ⊨ Q` to an equation of **two totally
typable pure jumps**. Add a two-valued input. Always admit left,
and admit right on `P ∧ ¬Q`. Compare returning the input with
returning left. Thus `preserves` shows that typicality forces every
standard entailment expressible this way to hold throughout the
class, even at unrestricted exits.

For concrete positive and negative results see
[fixed heaps and reserved cells](../ssa-heap-typicality.md).
[Standard typicality fails](ssa-morphism-cells.md) even with fixed
data laws and all thirteen typed heap equations. The new proof
validates the reserved-cell model against §§4.7–4.8. It applies
when points-to can vary and the language can test coverage by
logical cells. The fixed-points-to result on finite heaps still holds.

## Reproduce

Build with `lake build --wfail +Silmaril.SSA.MorphismCompleteness.Universality +Silmaril.SSA.MorphismCompleteness.Typicality`.
Run the following with `lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.MorphismCompleteness.Universality
import Silmaril.SSA.MorphismCompleteness.Typicality

open SSA SSA.Ref SSA.Std Silmaril.SSA.MorphismCompleteness
open Allocation

example (w : Heap ℕ) (x y : ℕ) (h : w.val y = some (.name x)) :
    x ∈ targets (standardCells ℕ) w y := (standard_targets w y x).mpr h

example (keep : World → Prop) (h : keep (standard ℕ)) :
    ¬ (language (fun i : {A // keep A} => i.val)).C1
      ⟨standard ℕ, h⟩ (specs ℕ) (SSA.HeapTypicality.effects ℕ) :=
  not_C1 keep h _

#check valid (Γ := []) (standard ℕ)
#print axioms not_C1
#print axioms typed_entries
#print axioms Entailments.preserves
```
