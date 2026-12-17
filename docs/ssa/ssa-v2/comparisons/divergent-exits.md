# S8 · Exactly which inputs remain?

**Only inputs where both programs may diverge need a partial comparison.**
This is a necessary and sufficient reduction of each region and label
equation at either flag. It leaves the original exits intact. Some of
these inputs also have returning runs.

[Neel Krishnaswami][notice] wrote *ssa-v2*. At revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, he asks about multi-step
lifting in `notes/concurrent/theorems.md` §6.1. See also
`notes/lab-assertions.md` §6.1 and `notes/lab-assertions-issues.md`
issue 2. The operational characterization and reduction below are
new Silmaril proofs for his unmodified threaded heap calculus.

## The exact domain

Import [`Silmaril.SSA.RestrictiveExits.Divergence.Thms`][header].
Use embedded real code over `Std.sig` with `thr`, `specs`, `eff` and
`ax` over any infinite name type with decidable equality.
[`MayDiverge`][defs] uses the original `Machine.Diverges` predicate
on the first segment and the physical heap of the owned part alone.
This covers reaching bottom as well as an infinite run. No observer,
other threads or extra frame participate in the test.

| In `Silmaril.SSA.RestrictiveExits.Divergence` | Result |
| --- | --- |
| `twp_iff` | For any fixed exclusion sort and exit refinement, the inductive domain of a region is exactly the partial domain minus the inputs where it may diverge. No typing is assumed. |
| `total_reg_iff`, `total_lab_iff` | A total typing is equivalent to a partial typing at the **same** grade or entry promises and absence of may-divergence at every admitted input. |
| `agree_reg`, `agree_lab` | With one partial typing, full λ_lab equality preserves may-divergence pointwise on the admitted inputs. |
| `region`, `label`, `label_at`, `sub_label` | Restrict the precondition or each label entry to those inputs. Preserve every entry grade. |
| `equation_reg_iff`, `equation_lab_iff` | Given full λ_lab equality, the original `CDer` comparison holds iff the restricted one does. The region theorem needs only the first typing. The label theorem uses both at the same promises. |

The [proof][proof] uses the [operational bridge][ro] without a
read-only grade. At the entire partial domain reconstruct a typing
and use Krishnaswami’s `SafeD.not_faults_cut`. Nondivergence now gives
membership in the inductive domain. In reverse, [total reconstruction][total]
and `CValidRegT.not_diverges_cut` exclude divergence there. A reflexive
inner equation restores the original grade. Both calculations are
invariant under full λ_lab equality. Consequence restricts an equation
to the divergent inputs. Conversely, `eqOr` combines that comparison
with total lifting on the inductive domain. Arrow application and
product projections give the corresponding result for each label entry.

## What the reduction leaves open

The [client][client] tests a loop that chooses between returning
and repeating. On the empty heap, the returning choice defeats the
partial calculation with impossible exits. The repeating choice
defeats the inductive calculation. The client proves **both** an
actual ordinary exit and possible divergence on this input. Pure
uniformity adds a dead entry. Both layouts admit partial typings.
The client instantiates both reductions without assuming the rewrite
derivable.

For the [nonreturning scheduler][outer], the two fork-law tests still
leave the combined calculus open. Neither the domain identity nor
agreement on divergence proves unrestricted outer S8 on these inputs.
No removal or cut typing is used. The first-segment cut here is a tree
operation in the semantic test.

```sh
t=Silmaril.SSA.RestrictiveExits.Divergence.Thms
lake build --wfail "+$t"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/DivergentExits.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/RestrictiveExits/Divergence/Defs.lean
[header]: ../../../../Silmaril/SSA/RestrictiveExits/Divergence/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/Divergence
[client]: ../../../../tests/ssa/DivergentExits.lean
[total]: ../../guides/ssa-heap-total.md
[ro]: read-only-exits.md
[outer]: partial-outer.md
