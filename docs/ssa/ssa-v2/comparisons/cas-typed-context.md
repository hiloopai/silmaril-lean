# Substituting choice in resource-typed contexts

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §6 at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, asks about the equation
between two competing CAS operations and primitive choice. See the
[original pin and third-party credits][notice]. These are new Silmaril
proofs over his [run-order rules](../krishnaswami-run-order.md)
at `aec6fb553e800aebde68380dab7b86ef6da49fba` and
[atomic erasure](../krishnaswami-atomic-erasure.md)
at `689b6d0ecb6b53ec173fd19382d91d3a749f3f63`.

**With the initial main-thread obligation at the hole, every satisfiable
typed context agrees on the result and last-value heap.** With a
level-zero obligation and no locks, the hole can occur in a child.
For that case the comparison reduces exactly to a comparison on the
physical, ghost-free scheduler. The general interleaving proof on that
scheduler remains open. Full-history equality fails even in a typed
context and even after removing ghost instructions.

## Which statement applies?

Import [`Silmaril.SSA.CASTypedContext.Thms`][api]. The namespace is
`SSA.CASTypedContext`. Use [the common endpoint typings](cas-choice-typing.md)
for either `number` and `pick` in the unmodified signature, or
`flipCas` and `primitive (tested A)` with the Boolean pure test.

| What is known | Result |
| --- | --- |
| The literal closed hole is in the main thread | [`CASContinuation`](cas-continuation.md) compares returns, faults, divergence and deadlock without resource premises. |
| The context types, its input is satisfiable and the hole requires `obsA n O` with `(n, O) ≠ (0, ∅)` | `flipCas_context` and `number_context` give the same four comparisons for every initial view and memory. No position hypothesis. |
| Any typed placement and a framed start | `erase_plug` rules out faults on both machines and equates their ordinary outputs for **one filling**. `projected_iff` reduces equality between **two fillings** to the physical comparison. |
| A child position and a satisfiable outer input | `child_input` gives a part satisfying the hole input whose obligation is absent or `obs 0 ∅`. `child_iff` classifies all obligation-only hole inputs exactly. |

[`At`][defs] is Krishnaswami's `CCtxDer` at the common input and
return assertion. The hole and program have empty value contexts and
an arrow exit. Their return types and stoup effects may differ.
The context may use any rule set on its fixed subterms allowed by
`NoRoInv`. The endpoint proofs need no region axioms.
[`Initial`][defs] splits physical memory into an owned part and a
compatible frame. The view must be current for the owned part. Its
last-value heap, empty cells and thread resources, and the initial
obligation must satisfy the **outer** precondition. `Initial.main`
uses empty owned memory, so the entire starting memory can be a frame.

## Why the position restriction is exact

A path to a literal empty-context hole can put a label around the
region or place it in a forked child. Binders that extend the value
context cannot lead to that hole. There is no equivariant closed pure
thread or lock name. The [position proof][position] follows this path
through the actual context derivation, including renaming of the hole
under existential weakening.

Every formula in this instance has level zero. At a fork, a satisfiable
parent input gives a child part at `obs 0 ∅`. The parent's pure fact
holds for that part too. A context frame can keep the obligation
outside the hole. It cannot produce a different obligation.
Thus a hole requiring the initial `obs ⊤ ∅` cannot run in a child.
An input of `emp` demands no obligation and has no such exclusion.

Conversely, [`joined_der`][joined] types an enclosing fork for any
return type. Its child runs the hole and returns unit. Its parent
joins and keeps its own assertion. The witness in `child_iff` has a
framed initial state at **any** view and memory. This is a sharp
placement theorem. It does not identify the two sets of child runs.

## Why ghost checks can be removed

1. [`valid_plug`][plug] proves partial semantic validity for every
   run-order context over a moded safety relation with operation
   exchange. It admits open holes and label contexts in the induction.
   The rules at flag `false` must exclude `roInv`, `eqEffectReg` and
   `eqEffectLab`. Fork uses the child's resources, the parent's pure
   fact and the original safety clause.
2. The [atomic specialization][erasure] uses the released `xPart`
   relation. To reuse `aSafetyPart` when pure operations change, bind
   the evaluated argument and witness as extra variables in the
   original signature. Their support is contained in that of the
   environment. Precision, freshness, the exchange and the full
   observation family are preserved.
3. `xPart_run` gives fault freedom of each complete annotated
   program. Krishnaswami's `CTm.perases_erased`, `outR_eq_of_perases`
   and `ETm.prelab_den₀` then give equality with its runs on
   `RAV.Atomic.mach`. This does not assume that a raw ghost guard
   ignores a live extra cell.

## Observation and remaining question

`observed` runs on the annotated machine. `projected` runs the
instruction erasure on the physical machine. Both apply
`(RAV.over A).eraseRun` **at return** to retain the result and the
last value of each allocated address, modulo restriction of fresh
names. The inner `none` records possible divergence. A possible
fault masks the set with outer `none`, excluded here by the framed
typing. Ordinary `outR` has no deadlock marker. The erasure comparison
makes no claim about equality of the deadlock-extended outputs.

For a child, sibling steps can interleave while the private cell and
its two contenders are live. A proof must match such physical schedules,
fresh-name restrictions, exit heaps and possible divergence. The
[existing comparison](cas-continuation.md) handles stale names **after**
cleanup. The [typed discriminator](cas-choice-typing.md) still
separates physical histories after ghost-code erasure, but its
last-value heaps agree. There is no separating projected typed context
or syntactic equation established here.

## Reproduce

The [observation client][client] uses the initial hole obligation, a
real level-zero child and the full-history discriminator on the erased
machine. The [frame client][frame] uses the empty-to-empty typings
and the context frame rule.

```sh
set -e
api=Silmaril.SSA.CASTypedContext.Thms
make check CHECK_TARGETS="+$api"
for f in tests/ssa/cas-typed-context/*.lean
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASTypedContext CASChoiceTyping
lake env leanchecker --fresh "$api"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CASTypedContext/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASTypedContext/Defs.lean
[plug]: ../../../../Silmaril/Proofs/SSA/CASTypedContext/Plug.lean
[position]: ../../../../Silmaril/Proofs/SSA/CASTypedContext/Position.lean
[erasure]: ../../../../Silmaril/Proofs/SSA/CASTypedContext/Erasure.lean
[joined]: ../../../../Silmaril/Proofs/SSA/CASTypedContext/Joined.lean
[client]: ../../../../tests/ssa/cas-typed-context/Observations.lean
[frame]: ../../../../tests/ssa/cas-typed-context/Frame.lean
