# Base S7 · Recovering a loop from one unfolding

**Neel Krishnaswami**, *ssa-v2*, [notice][notice], revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.6 and 6.1,
`notes/lab-assertions-theory.md` §§1.6–1.8 and 8.3, and
`lean/SSA/Ref/{Beta,Sound}.lean`. The proofs below are new.

**Either typing suffices for every contextual β step on embedded λ_lab
under the original heap rules, including total loops.** Keep the
precondition, exit, all effect promises and mode. Derive the equation
at the same contract. Multiple disjoint steps may occur in one pass.

| Question | [Public API in `SSA.BasePreservation.FoldLoop`][api] |
| --- | --- |
| Can one recover an invariant from a typed unfolding? | [`of_unfold`, `fold`][root] require no `roInv` in the proof, but admit refined code, both effect transfers and arbitrary action and equation tables. [Forward unfolding][forward] already works without transitivity. |
| Can different recursive occurrences have different variants? | [`of_loop`, `Ranked.check`][collect] collect one invariant. [`merge`, `prepend`][sum] combine domains and add a first round. [`close`][close] hides a parameter. |
| May the input proof use active read-only invariance? | `Ranked.fold` accepts any partial proof given a separate variant check. With the original contracts, `real_fold` needs only that the unfolding is embedded. |
| Does the reverse step work under both binders and inside total loops? | [`expand_reg`, `expand_lab`, `reg_iff`, `lab_iff`][context] cover all of [`Contract`][pass] on embedded programs. Only the expanded syntax must be supplied as an embedding. |

All results use `Std.model N` for infinite decidable names and
`HeapTypicality.effects N`. The embedded results fix the five
`Std.specs` and empty equation table. They allow every base inference.
The steps include let, products, sums, jump to lambda, stoup substitution,
both label projections and fix unfolding.

## Why one unfolding suffices

[Factor the substitution](base-stoup-expansion.md) of the exit paired
with the loop. The loop component types the recursive calls. Generation
may check several domains or hide a variable. Combine the domains by
an ordered sum of variant sorts. An [empty-heap frame][index] records
each injection so the old index can be hidden. The first round gets
a new unit index above every old index. No order needs to be transitive.

For embedded syntax, [regularize the reduct](base-total-exits.md).
Reverse the pass through this typing, using the loop construction and
[value expansion](base-value-expansion.md) at the roots. The embedded
equation then restores the original effects.

## Boundaries

[Ghost counterexamples](base-fix-beta.md) refute both unrestricted
directions of refined fix β, even inside either thread.
[Parallel rewriting](base-par-beta.md) transports typings of changes
to embedded programs in either thread or the join. The base equations
lack congruence for a parallel node. The new equivalences concern
sequential syntax and need no [unrestricted weakening](base-change-exits.md).

## Public client

```lean
import Silmaril.SSA.BasePreservation.FoldLoop.Thms

open SSA SSA.Ref SSA.Std SSA.Conservativity.Sequential
open SSA.BasePreservation SSA.BasePreservation.Escape

-- At any label contract, fold a total body that calls the first exit.
example {Γ : Ctx sig} {k : sig.LTy} (M : LTyR (model ℕ) Γ k) :
    let s : Lbl sig Γ k k := .stoup
    let t : Lbl sig Γ (.prod k k) k := .fst .stoup
    Proven (.lab .tot M (embed (model ℕ) (.fix s t)) M) := by
  intro s t
  let a := embed (model ℕ) s
  let b := embed (model ℕ) t
  have h : Proven (.lab .tot M (FixBeta.unfoldOnce a b) M) :=
    (RootBeta.expand (.fst a (.fix a b)) (by trivial) .stoup).1
  exact (FoldLoop.expand_lab (v := .fix s t) (.lab (.fix a b)) h).1

-- Reverse a change to the target of a jump, preserving the entire grade.
example {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
    (t : Lbl sig Γ l (.arr A)) (v : Tm sig .pure Γ A)
    {r : RTm (model ℕ) Γ l (.lab (.arr A))} (c : Contract (embed (model ℕ) t) r)
    (L : LTyR (model ℕ) Γ l) (P : Assn (model ℕ) Γ) (ε : Fx) :
    Proven (.reg .tot L (embed (model ℕ) (.app t v)) P ε) ↔
      Proven (.reg .tot L (.app r v) P ε) :=
  FoldLoop.reg_iff (.app v c)

#check FoldLoop.Ranked.prepend
#check FoldLoop.fold
```

```sh
mod=Silmaril.SSA.BasePreservation.FoldLoop.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
make check CHECK_TARGETS="+$mod"
```

[notice]: ../../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../../Silmaril/SSA/BasePreservation/FoldLoop/Thms.lean
[root]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Root.lean
[forward]: ../../../../../Silmaril/SSA/BaseStructure/Standard/Thms.lean
[collect]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Collect.lean
[sum]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Union.lean
[close]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Close.lean
[index]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Index.lean
[context]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FoldLoop/Context.lean
[pass]: ../../../../../Silmaril/SSA/BasePreservation/Context/Defs.lean
