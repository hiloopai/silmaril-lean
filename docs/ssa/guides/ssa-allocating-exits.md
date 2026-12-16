# Neel Krishnaswami’s threaded S8 on the standard heap

**One full partial typing suffices, even if both programs allocate.**
Given an unrefined λ_lab equation without pure uniformity, the pinned
threaded calculus derives the equation at the original entry and exit
refinements. The rewrite preserves the original partial region grade or
label promises. There are no side conditions on loops, intermediate
programs, assertions, or uses of equality-based effect transfer and
read-only invariants.

Neel Krishnaswami wrote *ssa-v2*, including the standard model, threaded
calculus, soundness proofs and single-step lifting results. The question
is in `notes/concurrent/theorems.md` §6.1, with background in
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-issues.md`
issue 2. This proof and client are new. They use revision
`80df7eaef18731316a51ccf036a32b6eb662b033` unchanged.
See the [notices and third-party attribution](../../../NOTICES/KrishnaswamiSSA).

## Contract and API

Import [`Silmaril.SSA.RestrictiveExits.Allocating`](../../../Silmaril/SSA/RestrictiveExits/Allocating.lean).
The namespace has the same name. Names range over any infinite type with
decidable equality. The model, formulas, specifications, effects and
region laws are exactly `SSA.Std.thr`, `specs`, `eff` and `ax`.
The endpoints are embedded λ_lab terms. The input
[`BasicEq`](ssa-concurrent-syntax.md) includes every pinned `LEqv`
rule except pure uniformity. Both thread-law flags are available in
the conclusion. An exit may constrain the resource as a function of
the environment and return value.

| Declaration | Guarantee |
| --- | --- |
| `heap_two_sided` | The equation in `SSA.Ref.CDer` from two full partial typings at the same refinements. |
| `lift_heap` | The stronger form using just the first typing. |
| `rewrite_heap`, `rewrite_heap_lab` | The equation and a partial typing of the second endpoint at the first one's grade or label refinement. |
| `inline_after` | Inline a continuation block after any heap action, including allocation. |
| `heap_on`, `heap_admits` | A single ghost sort witnesses [admission](ssa-restrictive-exits.md#how-to-obtain-and-use-the-precondition) for all inputs. `heap_on` accepts either mode and any rule set. |
| `heap_reg_iff` | Equivalence of partial region typability at some grade and admission at some ghost sort. |
| `wp_read_only` | For a typed read-only region, at an entry resource `g` satisfying its precondition, replace any exit family `Q x` by `Q x ∩ {g}` in `wp` without changing the ghost sort. |

## Why a stored pointer matters

Consider the heap `0 ↦ ptr(1)`. Address 1 is free. A new singleton
at 1 separates from the heap, but no operational allocation there can
return 1. Heap support includes stored names as well as keys.
[`Temporary.mismatch`](../../../Silmaril/SSA/RestrictiveExits/TemporaryClient.lean)
checks both facts. The backwards calculation can exclude a finite set
using the support of a ghost value. The operational set of known names
can grow around a loop. The proof need not encode that set in a ghost
or identify the two allocation results.

The key observation is that the standard pure instructions are a
numeric constant and conversion of a location into a storable value.
There is no test for equality of names. Allow different concrete names
to have the same abstract image, keeping the map one-to-one on
**live keys**. An operational allocation could, for instance, use 2
and extend the map by `2 ↦ 1` while retaining `1 ↦ 1`. The live
keys 0 and 2 still have distinct images. A stale concrete address
cannot act on the new cell through this alias because operational
safety requires a live concrete key for reading, writing and freeing.

## Proof and source correspondence

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits)
use the following parts of the pinned `lean/SSA/` development.

1. `Correspondence` relates values, environments and label inputs
   using a finite partial function. Each pure term preserves it by
   induction (`Std/Sig.lean`, `Ref/Model.lean`).
2. `LiveCells` matches every live cell in both directions, including
   its value. The abstract heap is uniquely determined by the concrete
   heap and map. This remains true under any extension of the map.
3. `RelatedSteps` checks all five symbols against `Std/Model.lean`
   and `Std/Specs.lean`. For a safe concrete action, every compatible
   abstract post-state admits a matching concrete step. Allocation picks
   a name outside the map's domain, known names, heap support and
   argument support. Separation guarantees the new abstract key is free.
4. `RelatedReturns` and `RelatedLoop` track `SafeD` and `EndsIn`
   for the concrete continuation (`Thread/Parts.lean`,
   `Thread/Ends.lean`). The postfixed loop invariant carries a
   related input, concrete heap, and an extension of the starting map.
   These witnesses can change on every iteration. Abstract tokens and
   the lockset remain fixed.
5. `Allocating` uses `CDer.valid_std` and `EffAt.ro_ends`
   (`Conc/EffStd.lean`, `Conc/EffRo.lean`, `Std/EqTEqEff.lean`).
   The initial map is the identity on the input and initial heap
   support. When the concrete continuation returns its initial heap,
   uniqueness forces the abstract heap to be exactly the initial one.
   This justifies each `roInv` step in the existing
   [typing induction and lifting proof](ssa-restrictive-exits.md).
   The exit assertion is never transported through a many-to-one map.

## Checked SSA rewrite

[`Temporary`](../../../Silmaril/SSA/RestrictiveExits/Temporary.lean)
allocates a temporary cell, frees it and enters a local block.
The rewrite inlines the block and simplifies a projection.
`both_allocate` excludes the previous allocation-free criterion on
either side. The original typing uses the pinned `allocFree` law
(`Std/AxAgree.lean`), `eqEffectReg`, and `roInv`. The pointer formula
has a witness at every pair of input locations. This client illustrates
the theorem without asserting that every typing must use these rules.

Save the following as `AllocatingClient.lean`.

```lean
module

import Silmaril.SSA.RestrictiveExits.TemporaryClient

open SSA SSA.Ref SSA.Std
open scoped ProdAlg
open Silmaril.SSA.RestrictiveExits
open Temporary

example : ∃ w ∈ formula.assn.sat (((), 1), 0), w.1.1 = pointer := witness 0 1

example (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg b keep (before.emb (thr ℕ)) (after.emb (thr ℕ)) formula.assn) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.reg .part keep (after.emb (thr ℕ)) formula.assn Fx.one) :=
  Allocating.rewrite_heap calculation typed

#print axioms Silmaril.SSA.RestrictiveExits.Allocating.heap_two_sided
#print axioms Silmaril.SSA.RestrictiveExits.Allocating.wp_read_only
#print axioms Silmaril.SSA.RestrictiveExits.Temporary.simplify
```

```sh
lake build --wfail +Silmaril.SSA.RestrictiveExits.TemporaryClient
lake env lean -DwarningAsError=true -DautoImplicit=false AllocatingClient.lean
lake env leanchecker --fresh Silmaril.SSA.RestrictiveExits.TemporaryClient
```

## Limits

This settles the allocating case for the pinned standard threaded
instance without pure uniformity. It leaves the
[general counterexample](ssa-restrictive-exits.md#counterexample-to-two-sided-lifting)
and [uniformity separation](ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general)
intact. The argument gives no generalization to a language with name
comparison or a different primitive specification. It proves neither
preservation of termination nor the separate sequential `Ref.Der` claim.
It makes no completeness claim about arbitrary concurrent programs.
