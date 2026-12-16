# Neel Krishnaswami’s SSA — typed C2

**Neel Krishnaswami** wrote *ssa-v2*, posed C2 in
`notes/lab-assertions.md` §6.4 and proved the unrefined dispatch laws.
See the [attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The typed formulation and refined proofs here are new Silmaril work.
They use the original rule table without changing the port.

**[Typed C2 is proved](Complete/README.md).** Import
[`Silmaril.SSA.TypedCompleteness.Complete.Thms`](Complete/Thms.lean)
for `SSA.TypedCompleteness.Complete.typedC2`, the comparison criteria
and a linked-heap example. The parent header below proves the first
reduction used in the theorem.

## Reduction to one exit

[**`typedC2_iff_singleExit`**](Thms.lean) proves `TypedC2 N ↔ SingleExit N`.
It suffices to solve the typed problem at **one arrow with identity exit
effect**. The precondition and data context are unchanged. The reduction
works on all finite trees of exits, including empty ones, and has no
bound on owned heaps, external frames or surviving private names.

[Unrestricted C2](../AssertionCompleteness/Targets/Defs.lean) requires
only semantic validity. The [allocation counterexample](../AllocationFreshness/README.md)
has an underivable exit contract. [`CompleteAt L P`](Defs.lean) requires
two actual partial typing derivations at that same `L` and `P`. Their
effects may differ. The terms are real and loop-free, with read, write,
allocation and free allowed. `EqReg` compares nominal outcomes in every
frame and checks the two semantic typings. The conclusion is one
`Ref.Der` equation on the given terms in `Std.specs N` and
[`HeapTypicality.effects N`](../HeapTypicality/Blocks/Defs.lean).
Names have decidable equality and form an infinite type.

## How to use the reduction

The [API](Thms.lean) is in `SSA.TypedCompleteness`. All the syntactic
transport lemmas admit any specification table over the standard model.
No extra equations or restrictions on the endpoint derivations are needed.

| Pinned source | New API | Meaning |
| --- | --- | --- |
| `lean/SSA/Trans/Dispatch.lean` | `typed_tab`, `tab_cong`, `typed_pack`, `typed_unpack`, `unpack_pack` | Refined versions of tabulation and the label retraction. |
| `lean/SSA/Ref/{Term,Assn,Judge}.lean` | `encode_den`, `encode_valid`, `encode_typing` | Exact tree equality, equivalence of validity and preservation of the region effect and mode. |
| `lean/SSA/Ref/{Subst,Sound}.lean` | `decode_encode`, `encode_equation`, `encode_iff` | Transport and reflection of equations for the original typed syntax, even with recursion. |
| `notes/lab-assertions.md` §6.4 | `encode_straight`, `of_tagged`, `typedC2_iff_singleExit` | Specialize to loop-free heaps. A typed counterexample would remain a counterexample after encoding. |

For a label product, `l.erase` carries a sum tag as well as the payload.
[`packed L`](../FootprintCompleteness/Dispatch/Defs.lean) selects the
original assertion at that tag. `encode r` binds the pinned
[`LTm.unpack`](../Krishnaswami/Trans/Dispatch/Defs.lean) to the exits of
`r`. `decode` binds `LTm.pack` to the tagged exit.

The [tabulation proof](../../Proofs/SSA/TypedCompleteness/Tabulation.lean)
uses [support-preserving substitution](../BaseStructure/Thms.lean).
Wrapping a value in either sum injection preserves its name support,
which matters for derivations using `replace`. In
[the retraction](../../Proofs/SSA/TypedCompleteness/Retraction.lean),
arrow and sum beta followed by label eta recover the stoup.
[Stoup beta](../../Proofs/SSA/TypedCompleteness/Reduction.lean) substitutes
the decoder into the encoder only. The inner stoup let keeps `r` out
of scope, so its existing typing supplies the necessary premise even
if it used read-only invariance. Subtyping first assigns identity
effects at the exits. `effEq` restores the original exit effects.

## From one exit to completeness

A single outer arrow can still have a sum payload, internal label
products and stoup lets. The proof proceeds in these steps.

1. [Change exits](Permissive/README.md) on an original equation
   when both programs already type at the desired contract.
2. [Derive a direct block](Direct/README.md) using unrefined
   normalization and sequential S8.
3. [Retain only visited cells](Core/README.md) and name the
   resulting bounded input heap with a ghost.
4. [Preallocate cells](Reserve/README.md) and [match all reserved
   names](Complete/README.md), using finite disjunction to combine
   the possible matchings across inputs.

The [allocation-free theorem](Existing/README.md) needs neither
typing. [Dependent allocation chains](ChainEquations/README.md)
admit separate exact tests for typability and agreement.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Thms +Silmaril.SSA.HeapTypicality.Examples.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Thms'
```

Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.
[`Examples.alloc_run`](../HeapTypicality/Examples/Thms.lean) gives
the retained names in the allocation example.

```lean
module
import Silmaril.SSA.TypedCompleteness.Thms
import Silmaril.SSA.HeapTypicality.Examples.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (realize)

example : TypedC2 ℕ ↔ SingleExit ℕ := typedC2_iff_singleExit

-- Two exits with different refinements. Return left after k allocations.
-- No heap-size bound. All k names can survive in the heap.
example {Γ : Ctx sig} (k : ℕ) (P : Assn (model ℕ) Γ) :
    let l : sig.LTy := .prod (.arr .unit) (.arr .unit)
    let L : LTyR (model ℕ) Γ l := .prod (.arr _ .top .one) (.arr _ .bot .none)
    let r : Reg sig Γ l := .slet (.fst .stoup) (Examples.allocate k)
    Der (specs ℕ) (effects ℕ)
      (.eqReg L (realize (model ℕ) (decode l (encode r))) (realize (model ℕ) r) P) :=
  decode_encode (.sletReg (.fst .stoup) (Examples.alloc_total k P).forgetReg)

#print axioms SSA.TypedCompleteness.tab_cong
#print axioms SSA.TypedCompleteness.encode_iff
#print axioms SSA.TypedCompleteness.typedC2_iff_singleExit
```
