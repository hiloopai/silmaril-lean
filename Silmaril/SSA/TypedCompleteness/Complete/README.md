# Typed C2 for Neel Krishnaswami’s sequential SSA

**Neel Krishnaswami** wrote *ssa-v2*, the heap semantics, the
sequential rule table and conjecture C2 in `notes/lab-assertions.md`
§6.4. See the [attribution and permission notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The typed formulation and completeness proofs are new Silmaril work.
The public port of the original rules is unchanged.

## Result

**Typed C2 holds.** For two real loop-free heap programs with
partial typing derivations at the **same** precondition and refined
exits, the following conditions are equivalent.

1. Their nominal outcomes agree on each admitted owned input.
2. The semantic equation holds in every external frame.
3. The pinned sequential rules derive the equation on the **given
   terms** at the **given contract**.

[**`Complete.typedC2`**](Thms.lean) proves [`TypedC2 N`](../Defs.lean)
for every infinite type of names with decidable equality. The effects
of the two typings may differ. The programs can mix reads, writes,
allocations and frees, branch on data, bind or select internal labels
and return through any finite tree of refined exits. No heap-size
bound, postcondition closure or limit on surviving private names is
assumed. Agreement includes the chosen exit, payload and final heap
up to nominal restriction.

**C2 with just semantic validity is false.** The
[one-allocation obstruction](../../AllocationFreshness/README.md)
has an underivable contract. Semantic safety alone does not supply the
two required syntactic typings at arbitrary refinements. The following
two useful cases dispense with them for *direct blocks*.

* At the universal post, bare safety of one side and equality of
  bare outcomes suffice on arbitrary inputs.
* At any refined post, semantic validity suffices with a uniform
  bound on the size of the admitted owned heaps.

## Public API

Import [`Silmaril.SSA.TypedCompleteness.Complete.Thms`](Thms.lean).
The declarations below are in `SSA.TypedCompleteness.Complete`.

| Declaration | When to use it |
| --- | --- |
| `typedC2`, `typed_iff` | Start with two original typings and a framed semantic equation. |
| `bare_iff` | Given those typings, compare outcomes on the owned heaps alone. |
| `permissive_iff`, `named_iff` | Direct blocks in the two cases above. [`named_iff_bounded`](../../HeapTypicality/Blocks/Thms.lean) converts the size bound. |
| `align` | For any nominal result type, align all binders of equal-size representatives while fixing a protected finite set. |
| [`Path`, `Together`](Defs.lean), `Path.size`, `Path.run`, `together_iff`, `of_together` | Match concrete executions of programs reserving the same number of cells. |
| `linked` | [Build a linked pair](../../../Proofs/SSA/TypedCompleteness/Complete/Example.lean) with a dependent initializer or with the reverse allocation order and a write. |

The signature, model and action specifications are `Std.sig`,
`Std.model N` and [`Std.specs N`](../../Krishnaswami/Std/Specs/Defs.lean).
The region-axiom slot is empty. [`HeapTypicality.effects N`](../../HeapTypicality/Blocks/Defs.lean)
uses the sequential standard effect predicates. The proof uses
the original [`Ref.Der`](../../Krishnaswami/Ref/Sound/Defs.lean).
Assertions are arbitrary equivariant predicates. Entailment and some
other rule premises use semantic reasoning, as in the original table.

## How one derivation covers all inputs

| Source in the pin | New proof |
| --- | --- |
| `lean/SSA/Trans/Dispatch.lean`, `Lab/Eqv.lean`, `Ref/Sim.lean` | [Pack the exits](../README.md), [change the post](../Permissive/README.md) and [inline control](../Direct/README.md) using [S8](../../RestrictiveExits/Sequential/Thms.lean). Each reduction also recovers the original equation. |
| `lean/SSA/Run/Prefix.lean`, `Model/Heap.lean` | [Retain a shared subheap](../Core/README.md) of size at most the sum of the two block depths. One ghost sort names it. Cancel the removed frame, including any stored pointers. |
| `lean/SSA/Ref/{Replace,GhostComm}.lean` | [Reserve zero cells](../Reserve/README.md) first, for the larger of the two allocation bounds. Initialize them when needed and free unused cells. Both tails are allocation-free. |
| `lean/SSA/Nom/{Support,Restriction}.lean` | [Align all names](../../../Proofs/SSA/TypedCompleteness/Complete/Names.lean) to obtain [two runs](../../../Proofs/SSA/TypedCompleteness/Complete/Path.lean) with the very same set of reserved names and the same concrete output. |
| `lean/SSA/Ref/Sound.lean` | [Select a matching position](../../../Proofs/SSA/TypedCompleteness/Complete/Select.lean), [compare tails](../../../Proofs/SSA/TypedCompleteness/Complete/Compare.lean) and [assemble the theorem](../../../Proofs/SSA/TypedCompleteness/Complete/Theorem.lean). |

Nominal equality constrains private names occurring in the result,
including addresses stored after their cells were freed. It leaves
discarded names unconstrained. Equal reservation counts make the
two sets of unmatched names equally large. A finite permutation
matches those sets while fixing the input, parameters and output.

For each possible position of the first left name on the right, move
it to the front by adjacent exchange. Equivariance extends agreement
at one such fresh name to every allowed choice at that input. Use
induction on the reservation count and the original one-name
replacement theorem at zero. There are finitely many positions
regardless of the heap size. Disjunction combines these derivations
even when different inputs require different orders.

What began as a comparison of exact heaps thus yields **one equation
for all admitted heap sizes**. The use of temporary ghost commands
and of the pinned simulation rule inside proofs places no additional
operations in the endpoints.

## Scope

The [real loop-free fragment](../../AssertionCompleteness/Targets/Defs.lean)
excludes recursion and scheduler choice. The result makes no claim
for arbitrary ghost or concurrent programs, bounded address spaces,
other effect tables, or restricted assertion languages. It is a
relative completeness theorem, with no decision procedure for
semantic entailment. No vector replacement principle is assumed.
The example below shows how to transfer a vector-table proof between
these typed real endpoints. General admissibility of that rule for
ghost syntax is a different question.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Complete.Thms +Silmaril.SSA.VectorTypicality.Rules.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Complete.Thms'
```

Save as `CompleteClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true CompleteClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Complete.Thms
import Silmaril.SSA.VectorTypicality.Rules.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (heapStraight realize)

example : TypedC2 ℕ := Complete.typedC2

-- Two live cells. The head stores the address of the node.
example {Γ : Ctx sig} (P : Assn (model ℕ) Γ) :
    Der (specs ℕ) (effects ℕ) (.eqReg (.arr (.base SBase.loc : sig.Ty) .top .one)
      (realize (model ℕ) Complete.nodeFirst) (realize (model ℕ) Complete.headFirst) P) :=
  Complete.linked P

-- Eliminate a vector-table proof at typed, real loop-free endpoints.
example {Γ : Ctx sig} {l : sig.LTy} {P : Assn (model ℕ) Γ}
    {L : LTyR (model ℕ) Γ l} {r s : Reg sig Γ l} {ε δ : Fx}
    (hr : heapStraight r) (hs : heapStraight s)
    (tr : Der (specs ℕ) (effects ℕ) (.reg .part L (realize (model ℕ) r) P ε))
    (ts : Der (specs ℕ) (effects ℕ) (.reg .part L (realize (model ℕ) s) P δ))
    (eq : Der (VectorTypicality.vectorSpecs ℕ) (effects ℕ)
      (.eqReg L (realize (model ℕ) r) (realize (model ℕ) s) P)) :
    Der (specs ℕ) (effects ℕ) (.eqReg L (realize (model ℕ) r) (realize (model ℕ) s) P) :=
  (Complete.typed_iff hr hs tr ts).mp (VectorTypicality.sound eq)

#print axioms SSA.TypedCompleteness.Complete.typedC2
#print axioms SSA.TypedCompleteness.Complete.bare_iff
#print axioms SSA.TypedCompleteness.Complete.linked
```
