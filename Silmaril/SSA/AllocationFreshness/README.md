# Neel Krishnaswami’s SSA — a counterexample to unrestricted C2

**Neel Krishnaswami** wrote *ssa-v2*, including the completeness question
in `notes/lab-assertions.md` §6.4, the sequential calculus and the nominal
heap model. The [attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
The counterexample, derivation invariant and characterizations below are
new Silmaril proofs. They leave the pinned port and all rule tables unchanged.

## Decision

[`not_C2`](Thms.lean) proves **`¬ C2 (Std.specs N) E`** for every
infinite name type with decidable equality and every sequential effect
algebra `E` of the standard model. The [public C2 proposition](../AssertionCompleteness/Targets/Defs.lean)
asks whether semantic validity implies derivability with the **same two
real programs, precondition and refined exits**.

The failure is in deriving the exit contract. Both programs are safe and
have identical computation trees. Even the self-equation of the first
program lacks a derivation at this contract. Completeness for equations
whose two endpoint typings have **already been derived at the given
contract** remains a separate question.

## One allocation suffices

The two [closed programs](Defs.lean) allocate a cell containing zero and
return its address `x`. `direct` jumps to the exit. `indirect` passes
the address through the identity label. It is exactly the routed form
from [FootprintCompleteness](../FootprintCompleteness/README.md).

* The input is `⊤`, admitting any finite owned heap.
* The exit assertion is `¬ ∃ y, y ↦ ptr(x) * ⊤`. No owned cell stores
  the returned address as a pointer. It uses ordinary points-to,
  complement, an existential and separating conjunction.
* The standard machine chooses a name outside the **support** of the
  input heap. Support includes its domain and all stored pointer values.
  Storing zero at the new address adds no pointer value.

For example, on a heap with just `p ↦ ptr(q)` and `p ≠ q`, address
`q` is unallocated but already mentioned. Reusing `q` violates the
postcondition. With `k` distinct pointers to unallocated addresses,
the postcondition rules out all `k` addresses. [`many_dangling`](Thms.lean)
constructs such a heap with exactly `k` cells for every `k`.

The [action specification](../Krishnaswami/Std/Specs/Defs.lean) exposes
a singleton joined to the preserved heap. Joining requires disjoint
**domains**. The stronger rule [`Der.opFresh`](../Krishnaswami/Ref/Sound/Defs.lean)
adds [`Assn.fresh`](../Krishnaswami/Ref/Assn/Defs.lean), freshness for
the **environment**. Ghost parameters can name dangling targets, but
each fixed standard data context has bounded support. The following
invariant shows why other proof rules cannot remove this restriction.

## API and proof

Import `Silmaril.SSA.AllocationFreshness.Thms` and open
`SSA.AllocationFreshness`. The entry points correspond to these parts
of the pinned development.

| Source | New declarations | What they establish |
| --- | --- | --- |
| `lean/SSA/Std/Model.lean`, `Model/Heap.lean` | [`alloc_exit`, `alloc_not_ro`](Step/Thms.lean), [`same_tree`, `valid_iff`, `total_of_fresh`](Semantics/Thms.lean) | Actual executions, validity in every external frame, and total deterministic nonblocking behavior. |
| `lean/SSA/Ref/{Judge,Sound,Assn}.lean` | [`Exceptions`, `Bounded`](Defs.lean), [`invariant`, `original`](Invariant/Thms.lean) | Every derivable typing and both endpoints of every derivable region equation obey the bound. |
| `lean/SSA/Std/{Sig,Specs}.lean` | [`context_bound`, `covering_type`](Support/Thms.lean), [`typed`, `derivable_iff`](Derivability/Thms.lean) | Exact capacity of ghost parameters. A bound suffices for an original derivation. |
| `notes/lab-assertions.md` §6.4 | [`unreferenced_derivable_iff`, `all_posts_iff`](Contract/Thms.lean), [`not_typable`, `not_derivable`, `counterexample`, `not_C2`](Thms.lean) | Sharp positive fragment and a negative answer for unrestricted pinned C2. |

For a region starting with allocation whose continuation returns
immediately in the tree semantics, `Bounded` tests the post on the heap
extended at every address outside the domain and a set `D`. The set can
depend on the entire input and environment. **Its cardinality has a
uniform bound.** This is a proof invariant. It does not change which
addresses the machine may allocate.

The [induction over Ref.Der](../../Proofs/SSA/AllocationFreshness/Invariant.lean)
uses soundness of the continuation for the action and action congruence
rules. Existential elimination retains the bound from the extended
context. Disjunction takes a maximum. Framing preserves the bound since
a candidate outside the combined domain is outside both parts. Read-only
invariance cannot apply on an inhabited input because the execution
grows the heap. A rule that requires typings of both endpoints, such
as replacement, inherits their bounds. Label judgements carry no bound
of their own. The induction permits arbitrary intermediates, including
loops and ghost code. `Std.specs` has no extra region axioms.

For this program pair and arbitrary input `P` and exit post `U`,

* `valid_iff` tests `U` at every address outside the heap and parameter
  supports (`EveryFresh P U`).
* `derivable_iff` tests `U` outside the domain and a uniformly bounded
  exception set (`Uniform P U`). Sufficiency uses one ghost whose
  support covers that set, `opFresh`, existential elimination, label
  eta and stoup beta. It uses `HeapTypicality.effects`.
* `all_posts_iff` proves that these tests agree at **all** exit posts
  exactly when `P` uniformly bounds the number of distinct addresses
  in `w.rng \ w.dom`. There is no size limit on allocated cells or
  pointers to them. This characterization concerns this pair alone.

## Extensions and limits

[Import Extensions.Thms](Extensions/Thms.lean) for the following checks.

* `indirect_route` identifies the dispatcher, and `every_size` gives
  an original derivation of the **same** equation on each
  `FootprintCompleteness.small k ⊤`. `basis_and_post` proves that
  `⊤` already has a basis of size zero and the exit assertion is
  not upward closed. Passing *all* size tests therefore need not
  produce a single unrestricted derivation.
* `class_valid` uses [fixed-heap typicality](../../../docs/ssa/guides/ssa-heap-typicality.md).
  All specified implementations with the same data, finite heap algebra
  and singleton points-to agree here. `not_fixed_C1` is limited to that
  class and its semantic assertion language.
* [Vector replacement](../VectorTypicality/README.md) produces stoup-let
  and exhale endpoints, even after substitution. `vector_entries`,
  `vector_iff` and `not_vector_C2` check the extended table separately.

The invariant also works for sound equation tables satisfying
[`BoundedEntries`](Invariant/Defs.lean) and using the standard allocation
specification. A calculus that exposes freshness for the entire preserved
heap, a stronger table without that property, or a language without the
displayed postcondition requires separate analysis. The result leaves
open the fully typed equational fragment and other formulations of C1.
It makes no claim about C3.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.AllocationFreshness.Thms +Silmaril.SSA.AllocationFreshness.Extensions.Thms
make check CHECK_TARGETS='+Silmaril.SSA.AllocationFreshness.Thms +Silmaril.SSA.AllocationFreshness.Extensions.Thms'
```

Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.AllocationFreshness.Extensions.Thms

open SSA SSA.Std SSA.Ref SSA.AllocationFreshness
open Silmaril.SSA.AssertionCompleteness (realize C2)
open SSA.HeapTypicality (effects)

example : ¬ C2 (specs ℕ) (effects ℕ) := not_C2 _

-- The very contract that fails to type is semantically total.
example : ValidReg .tot (.arr _ (unreferenced (N := ℕ) (Γ := [])) .one)
    (realize (model ℕ) direct) .top Fx.detNb :=
  total_of_fresh (valid_iff.mp (counterexample (effects ℕ)).1)

-- Recover derivability for arbitrary exit posts when all pointers
-- target allocated cells. No bound on the number of cells is needed.
example {Γ : Ctx sig} (P : Assn (model ℕ) Γ) (U : Assn (model ℕ) (.base .loc :: Γ))
    (closed : ∀ γ w, w ∈ P.sat γ → w.rng ⊆ w.dom)
    (h : EqReg (.arr _ U .one) (realize (model ℕ) direct) (realize (model ℕ) indirect) P) :
    Der (specs ℕ) (effects ℕ) (.eqReg (.arr _ U .one)
      (realize (model ℕ) direct) (realize (model ℕ) indirect) P) := by
  refine (all_posts_iff P .one).mpr ⟨0, ?_⟩ U h
  intro γ w hw
  rw [Finset.sdiff_eq_empty_iff_subset.mpr (closed γ w hw), Finset.card_empty]

#print axioms SSA.AllocationFreshness.not_C2
#print axioms SSA.AllocationFreshness.invariant
#print axioms SSA.AllocationFreshness.all_posts_iff
#print axioms SSA.AllocationFreshness.not_vector_C2
```
