# Base S2 · Comparing finite producers across fresh allocation

**One partial typing in the parameter context suffices for every caller
substitution.** For a finite heap producer at its original fresh exit,
[`of_typing`][api] derives the equation of the **unmodified** producer
and its specification. The premise can use the full heap table. The
conclusion needs only separately typed allocation expansion. The
[earlier alias-safety test](base-observed-heaps.md) drops out.

**[Neel Krishnaswami][notice]** wrote *ssa-v2*, the base calculus,
heap schemas and soundness proofs. See revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions.md` §§4.7–4.11, 6.1 (S2),
`notes/lab-assertions-theory.md` §§1.3, 1.9 and
`lean/SSA/{Ref/{Sound,Replace},Std/{Specs,AxAgree}}.lean`.
The comparison, substitution proofs and guarded example here are new.

For producers with feedback, existing labels or exhales, see
[weakening through recursive heap producers](base-heap-weakening.md).
That proof uses the full table and transports the producer typing too.

## Fix the producer first

- [`Observed.Path A d n`][path] admits a direct jump to one exit,
  abort, pure bindings and cases, explicit name generation, the five
  actions (allocate, read, write, free, choose) and functional
  observations. Each observation must give the same answer on any
  two offered parts of a common heap. The parts themselves may differ.
  The path bounds depth and generated names. It excludes existing
  label bindings and calls to other labels, feedback, parallel nodes,
  inhales and exhales.
- [`Parameters.Code`][code] keeps the replacement rule's assertions.
  At each parameter tuple, `P` admits at most one owned heap.
  [`NoChoice Q`][unique] still requires a unique heap and functional
  answer **for each fixed tuple and witness**. Different fresh witnesses
  can give different answers and heaps. No uniform witness or choice of
  pure expression across executions is required.
- Give one typing at `freshExit Q`. Its mode and both grades can be
  arbitrary, independently of the nonblocking grade stored in the code
  record. For **every** target context and pure substitution `σ`,
  compare `c.subst σ` with `RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)`
  at input `P.substS σ` and unrestricted return. The private witness now
  avoids the caller's names. The original code need not be retyped at
  this stronger exit.

## Which rules does the conclusion use?

The [three tables](allocation-congruence.md#which-equations-are-available)
share the 123 inference rules, five standard contracts, standard effects
and infinite decidable names. `Proven` has no region axioms. `WithAlloc`
adds only `allocNew` instances with both partial typings proved in
`Proven`. `WithHeap` admits the listed heap schemas at semantically
valid endpoints.

| [API in `SSA.HeapObservationCongruence`][api] | Result and proof |
| --- | --- |
| [`staged`][stage] | In `WithHeap`, pass each observation answer to a label. Preserve the full region typing and derive equality through fresh allocations, invariance and effect transfer. Leave existing labels and parallel nodes intact. No path premise. |
| [`partial_at_top`, `compare`][finite] | At an unrestricted exit, consequence and framing replace read-only invariance. Recover a replacement-free inline typing in the empty table, substitute, then recover both partial typings at each fresh allocation. Expand both sides around the tail equation in `WithAlloc`. Neither exact input nor `NoChoice` is needed here. |
| [`equation`, `of_typing`, `fresh`][producer] | [`Observed.strong`][strong] constructs a total nonblocking staged implementation at the stronger exit. Normalize it by replacement in the empty table. Compose in `WithAlloc`. For `equation` give any typing and check [`LocalPost`][local] on actual bare-heap runs. For `fresh` give the [single-address trial](base-isolated-cell.md). |
| [`call`, `site`][producer] | In `WithHeap`, stage the entire typed left binding and keep the caller's continuation. Reapply replacement using the staged producer and the typed right side. No shared intermediate exit is assumed. |
| [`Checked.substitute`, `Checked.weaken`][contexts] | Transport all four judgments in `WithHeap`. At each replacement to be transported, check the producer path and recurse on both caller proofs. The original producer typing stays in its own context and may use any rule. |
| [`meet`, `ex`][contexts] | Unite entry domains or hide a witness. [`Entry`][defs] supplies the equation and both partial endpoint typings with the same proof restriction. Return all three ordinary `WithHeap` derivations. Intermediate terms may depend on the witness. |

## Two tests of the boundary

[`Guarded`][guard] generates a pointer and allocates a temporary cell
holding it. The observation refuses a key equal to that pointer, then
the code reads, frees and returns the word. `typing`, `visible` and
`rejects` prove totality, uniform visibility and failure of the alias
test on the empty heap. `comparison` works at every substitution.

For the [isolated cell](inline-independence.md), the [client][client]
proves that the **same** one-address equation fails in `Proven` and
holds in `WithAlloc` and `WithHeap`. The visible example makes no
empty-table underivability claim. General visible S2 in the empty
table, unrestricted S2 in the richer table and the unrestricted
[entry equations](../release.md#base-19-record-equations) remain
outside these results.

## Reproduce

```sh
m=Silmaril.SSA.HeapObservationCongruence.Thms
e=Silmaril.SSA.BasePreservation.InlineModel.Thms
lake build --wfail +$m +$e
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/HeapObservationCongruence.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 HeapObservationCongruence
make check CHECK_TARGETS="+$m +$e"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/HeapObservationCongruence/Thms.lean
[defs]: ../../../../Silmaril/SSA/HeapObservationCongruence/Defs.lean
[path]: ../../../../Silmaril/SSA/HeapTypicality/Observed/Defs.lean
[code]: ../../../../Silmaril/SSA/BasePreservation/Parameters/Defs.lean
[unique]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Replace/Defs.lean
[strong]: ../../../../Silmaril/SSA/HeapTypicality/Observed/Thms.lean
[local]: ../../../../Silmaril/SSA/HeapTypicality/Blocks/Defs.lean
[stage]: ../../../../Silmaril/Proofs/SSA/HeapObservationCongruence/Stage.lean
[finite]: ../../../../Silmaril/Proofs/SSA/HeapObservationCongruence/Finite.lean
[producer]: ../../../../Silmaril/Proofs/SSA/HeapObservationCongruence/Producer.lean
[contexts]: ../../../../Silmaril/Proofs/SSA/HeapObservationCongruence/Contexts.lean
[guard]: ../../../../Silmaril/Proofs/SSA/HeapObservationCongruence/Guarded.lean
[client]: ../../../../tests/ssa/HeapObservationCongruence.lean
