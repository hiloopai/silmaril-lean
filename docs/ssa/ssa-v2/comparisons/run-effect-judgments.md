# Feedback and effect transfer on SC runs

A read-only body can take **arbitrarily many rounds**. At each
admitted entry, the loop is still below one return or bottom, with
the original names. No uniform return across entries, fitting-start
axiom, or termination premise is needed.

[Neel Krishnaswami][credit] designed *ssa-v2* and wrote its Lean
calculus and proofs. The references are `notes/concurrent/theorems.md`
T4 and `notes/concurrent/invariant-safety.md` §§7.1–7.3, 7.9–7.10,
in particular (L1), (L6), (L7) and (L9), at
`8534662a670c931932688fa01a0e2080c3c3ea1b`.
His `SC/Conc/EffOrderRules.lean` proves read-only sequencing and
transfer for the pool equation with thread-by-thread safety.
The [new proofs][api] are Silmaril's, dated 17 December 2026.
They use the [reserved interpretation](../reserved-effects.md) of §7.1.

## The read-only loop

[The tree theorem][ro] `ro_dagger` fixes a part `p`, a reservation
`D` supporting the body, and a feedback invariant `J`. The entry
`x` is supported by `D` and `(x,p) ∈ J`. Check each round at
`(z,p) ∈ J` with `supp z ⊆ D`. It must be read-only and valid
on runs with no principal stop and with `J` on reentry.
The proof uses W1, persistent actions, equivariance of the machine
and formulas, and no invention.

1. Restrict reentry to those pairs. Match each round with a return
   in its post at the unchanged part, or with bottom. A part admitting
   no start can use bottom. A return bound is supported by `D`.
2. Choose this comparison body on the restricted entries and bottom
   elsewhere. Every permutation fixing `D` fixes each chosen entry
   and bound individually. The family is therefore supported even
   when the original invariant has no finite support.
3. Pull the stronger reentry post back along refinement. Use
   [loop congruence on runs](iteration-on-runs.md) for both finite
   and infinite observations. The comparison loop can only return
   or be bottom by the least-fixed-point property of silent feedback.

`fixAt_ro` uses this result at **one** input of the typed label.
It checks each promised destination tag independently. `fix_ro`
assembles the full partial type when every inhabited entry promising
a tag also promises read-only. The [client][client] routes the second
entry through the first, proves the type with all three tags, and
computes the returned value.

## Which statements require composition laws?

| Rule | Scope |
| --- | --- |
| [`exits_bind`, `sletReg`, `sletLab`][seq] | Intersect the prefix's safety post with its exit tag. The safety witness chooses a lockset for the continuation. Known names include the return and the new part. Only the tree half needs `Binds` for the promised predicate and this pair of trees. |
| [`exits_dagger`, `fixAt`, `fix`, `fixTotal`][loop] | The assertion and tag on loop exits follow for **every** predicate. For the tree, use `Iterates` on the body and `Binds` at the final label. `fixTotal` hides the rank and proves the partial type. Well-foundedness and total safety are separate. |
| [`bind_ro`][seq], [`iter_ro`][ro] | The SC laws discharge both premises for read-only. The general rules expose the other premises. |
| [`effReg_iff`, `effLab_iff`, `reg_iff`, `lab_iff`][t4] | T4(b,c) for run effects. Given the [semantic pool equation](run-cong-interface.md), W1 suffices. The stoup of the claimed effect can differ from that of the equation. |
| [`forkJoin_iff`][t4] | An immediate join and sequential execution inherit each other's partial types, using only endpoint validity on runs, W1 and machine equivariance. The [thread law](run-cong-thread-laws.md) supplies the equation. |

T4(a) concerns derivability. [All standard heap derivations](run-effect-sound.md)
give the requisite comparison at either flag. In general the transfer results apply once a
derivation has supplied the semantic comparison. They require no
restriction on thread laws and no preservation premise for segment
predicates. Transfer of a total type still requires total safety of the
receiving program. [External waits](external-cuts.md) and segment
predicates remain separate. The client proves that the published
mixed choice has a full run type promising nonblocking, while it
fails the external check. Nothing here asserts that an effect
characterizes all cuts or that run validity gives thread-by-thread safety.

## Reproduce

```lean
module
import Silmaril.SSA.RunJudgments.Thms

open SSA.RunEffects.Judgment

#check ro_dagger
#check fixAt_ro
#check forkJoin_iff
```

```sh
lake build --wfail +Silmaril.SSA.RunJudgments.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.Example.Thms \
  +Silmaril.SSA.Refinement.ExternalCuts.Thms +Silmaril.SSA.RunEffects.SegmentBridge.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/Judgment.lean
lake env leanchecker --fresh Silmaril.SSA.RunJudgments.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunJudgments
make check CHECK_TARGETS='+Silmaril.SSA.RunJudgments.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunJudgments/Thms.lean
[ro]: ../../../../Silmaril/SSA/RunJudgments/ReadOnly/Thms.lean
[seq]: ../../../../Silmaril/SSA/RunJudgments/Sequence/Thms.lean
[loop]: ../../../../Silmaril/SSA/RunJudgments/Iteration/Thms.lean
[t4]: ../../../../Silmaril/SSA/RunJudgments/Transfer/Thms.lean
[client]: ../../../../tests/ssa/run-effects/Judgment.lean
