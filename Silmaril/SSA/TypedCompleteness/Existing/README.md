# Neel Krishnaswami’s SSA — C2 for reads, writes and frees

**Neel Krishnaswami** wrote *ssa-v2*, including the sequential assertion
calculus, heap model and C2 conjecture in `notes/lab-assertions.md` §6.4.
See [the attribution and permission notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033`. This
completeness proof, reduction of the remaining question and application
are new Silmaril work. The pinned rules and implementation are unchanged.

## Theorem

For **any two real loop-free programs using only reads, writes and
frees**, the following are equivalent.

1. On every admitted owned input there is a successful run of each
   program with the same exit, payload and final heap satisfying the
   exit assertion. The runs bind no names. No frames are tested.
2. Both programs are semantically safe at the contract and their
   nominal outcomes agree in every external frame (`Ref.EqReg`).
3. The **original** sequential rules derive the equation between
   those two terms at that contract.

See [`common_iff`, `equation_iff` and `derive`](Thms.lean). **Neither
typing is a premise.** Each valid endpoint in fact has a total typing.
No input size limit, upward closure of the post, or externally supplied
footprint is needed. All finite label products, control branches and
stoup lets are supported. `existing_iff` identifies the fragment by
excluding allocation anywhere in real [C2 syntax](../../AssertionCompleteness/Targets/Defs.lean).

The signature, model and action table are `Std.sig`, `Std.model N`
and `Std.specs N`. The [standard sequential effects](../../HeapTypicality/Blocks/Defs.lean)
use the pinned action predicates. The names are infinite with decidable
equality. As in the original `Ref.Der`, assertions are equivariant
predicates and entailments are semantic premises. The proof constructs
intermediate predicates from executions. This gives a derivation in that
calculus without claiming a decision procedure or completeness for a
restricted assertion language.

## Why the input can be unbounded

A safe execution needs only a bounded set of cells. That set can vary
with the input and need not include every pointer stored in it. In
particular the selected subheap need not satisfy the input assertion.

* **Replay.** Each of the three actions uses one address. For
  composition, take the union of the prefix and continuation addresses.
  Removing a frame whose domain avoids the union leaves both runs
  possible and removes the same frame from the output. Branches take
  the maximum of their bounds. `visits` adds the two counts for a
  stoup let, since the selected label may run after the body.
* **Typing.** Use existence of a concrete exit into the postcondition
  as the input assertion of a label body. At an action, name the
  specification ghost existentially. It fixes the returned value and
  the new footprint uniquely. This gives total, deterministic and
  nonblocking typings by induction on the **given syntax**.
* **Comparison.** Keep the cells visited by either program. Replaying
  on the shared input and cancelling the common remainder gives the
  same small output. One fixed data type can [name the small input](../../HeapTypicality/Blocks/Thms.lean)
  since its size is bounded by the sum of the two visit counts.
* **Derivation.** At each value of that ghost, the input is unique.
  Determinism makes the result and its heap unique as well. Apply the
  pinned one-name `Der.replace` to both programs, with a post
  independent of the fresh parameter. Frame the resulting equation
  with exactly those remainders that restore the requested post.
  Eliminate the input ghost with `exEq`. The [refined label retraction](../README.md)
  transfers the single-exit result back to the original two terms.

The result is **one derivation for all inputs**. The uniform bound is
on the number of visited addresses regardless of the size of the input
heap. The original table has no region axioms. No vector rule is used.

## API and source correspondence

Import `Silmaril.SSA.TypedCompleteness.Existing.Thms` and open
`SSA.TypedCompleteness.Existing`.

| Upstream source | Public declarations | Proof |
| --- | --- | --- |
| `lean/SSA/Run/{Defs,Compose}.lean`, `Std/Model.lean` | `Replays`, `footprint`, `shared_core` | [Composition](../../../Proofs/SSA/TypedCompleteness/Existing/Composition.lean), [footprints](../../../Proofs/SSA/TypedCompleteness/Existing/Footprint.lean) |
| `lean/SSA/Std/Specs.lean`, `Ref/{Assn,Judge}.lean` | `Returns`, `total_of_returns`, `total_of_typ`, `typing_iff` | [Action typing](../../../Proofs/SSA/TypedCompleteness/Existing/ActionTyping.lean), [label and region typing](../../../Proofs/SSA/TypedCompleteness/Existing/Total.lean) |
| `lean/SSA/Ref/{Replace,Sound}.lean` | `replace_real`, `Common`, `derive`, `equation_iff` | [Core equality](../../../Proofs/SSA/TypedCompleteness/Existing/Core.lean), [existential and frame rules](../../../Proofs/SSA/TypedCompleteness/Existing/Cover.lean) |
| `lean/SSA/Std/HeapAlong.lean` | `write_free` | [Eliminate a store before free](../../../Proofs/SSA/TypedCompleteness/Existing/WriteFree.lean) with any continuation in the fragment. |

At identity exit effects, the total typing has effect `Fx.detNb`.
`typing_iff` keeps the original exit effects and uses `Fx.none` for
the region. `replace_real` also works with allocation or recursion
when supplied a total nonblocking derivation at a functional one-name
contract on an exact input.

## Connection with general typed C2

[`failure_iff`](Thms.lean) gives an exact test for **failure** of
[typed C2](../Defs.lean). It is equivalent to finding one pair with
all of the following properties.

* Both terms are real and heap-straight. The left term contains
  allocation. This is a syntactic occurrence, possibly unreachable.
* There is one exit arrow with effect `Fx.one`. Both partial typings
  are derivable at precisely that post and input, with effect `Fx.none`.
* The nominal outcomes agree on every admitted **owned** heap.
* The pinned table cannot derive the equation at this contract.

The reverse implication uses [`bare_iff`](../../FootprintCompleteness/Thms.lean)
and typing soundness to recover validity in every frame. The [typed completeness theorem](../Complete/README.md)
rules out such a pair. Allocation can bind names that survive in
the result or heap, so agreement need not identify the same concrete
output. The [unrestricted C2 counterexample](../../AllocationFreshness/README.md)
fails a required typing. The [vector replacement theorem](../../VectorTypicality/README.md)
uses an extended table.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Existing.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Thms +Silmaril.SSA.TypedCompleteness.Existing.Thms'
```

Save the following as `ExistingClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true ExistingClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Existing.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

open SSA SSA.Ref SSA.Std SSA.SepAlg SSA.HeapTypicality
open SSA.TypedCompleteness.Existing
open Silmaril.SSA.AssertionCompleteness (realize)

-- Remove the dead store. Return through the left label and preserve
-- the exact assertion F on the remaining heap, of any size.
example {Γ : Ctx sig} (x : Tm sig .pure Γ (.base .loc))
    (v : Tm sig .pure Γ (.base .val)) (F : Assn (model ℕ) Γ) :
    let l : sig.LTy := .prod (.arr .unit) (.arr .unit)
    let L : LTyR (model ℕ) Γ l := .prod (.arr _ F.wk .one) (.arr _ .bot .none)
    let r : Reg sig Γ l := .app (.fst .stoup) .unit
    let s : Reg sig Γ l := .op .free x r.wk
    Der (specs ℕ) (effects ℕ) (.eqReg L
      (realize (model ℕ) (.op .write (.pair x v) s.wk)) (realize (model ℕ) s)
      ((ptAny x).star F)) := by
  refine write_free x v trivial ?_
  rintro γ w ⟨_, g, ⟨old, rfl⟩, hg, hj⟩
  obtain ⟨hv, _, _, he⟩ := of_join_single (join_comm hj)
  refine ⟨(w.hdom _).mpr (by rw [hv]; exact Option.some_ne_none _), ?_⟩
  rw [← he]
  exact ⟨Sum.inl PUnit.unit, g, .ret _ _, hg⟩

#print axioms SSA.TypedCompleteness.Existing.equation_iff
#print axioms SSA.TypedCompleteness.Existing.failure_iff
```
