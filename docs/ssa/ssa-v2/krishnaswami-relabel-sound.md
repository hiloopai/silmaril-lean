# Running an erased program without ghost steps

**Neel Krishnaswami’s standard release/acquire (RA) machine now has both
partial and total correctness theorems for erased programs.** The annotated
program runs on `(SSA.RAV.overT 𝔸).MR`. Its erasure runs on
`SSA.RAV.mach 𝔸`, whose signature has only the standard actions.
The two have equal ordinary outputs and neither faults under the
partial-mode hypotheses below.

Krishnaswami wrote the calculus and proofs in *ssa-v2* at
`b386361f1474bef0a1fa8e1767dde391a16f02b7`. Silmaril publishes the
[versioned import](../../../Silmaril/SSA/KrishnaswamiRelabelSound/Thms.lean)
with his permission. See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md#erasure-on-the-standard-ra-machine),
[file hashes](delta-relabel-sound.tsv) and [declaration names](relabel-sound-names.tsv).

## Which theorem applies?

New names in this table are relative to `SSA.RelabelSound`.
There are two distinct comparisons. The first removes ghost code from
the **program**. The second removes ghost actions from the **machine**
running the already erased program.

| Input | Result |
| --- | --- |
| An erased region `e`, an interpretation `I`, a thread model `T`, an environment `γ` and `hM : M'.restrict I.inclG.withView = MR` | [`ETm.outR_den₀`, `faults_den₀_iff`, `exitsV_den₀_iff`, `poolTripleV_den₀_iff`, `poolTripleTotalV_den₀_iff`](../../../Silmaril/SSA/KrishnaswamiRelabelSound/RA/EraseTyped/Thms.lean) compare `e.tree T γ` on `M'` with `e.den₀ T γ` on `MR`. |
| Standard actions, a closed region typed in partial mode | `RAV.run_triple_er_mach_std` gives the framed triple on the physical machine. `RAV.outR_er_mach_std` gives ordinary output equality and fault freedom on both machines. |
| Standard actions, a closed region typed in total mode with the specified observation postcondition | `RAV.run_tripleTotal_er_mach_std` gives the framed triple and excludes divergence and deadlock. |
| The atomic stage | [`RAV.Atomic.CTm.outR_er_mach` and `RAV.Atomic.CDerOn.run_triple_er_mach`](../../../Silmaril/SSA/KrishnaswamiRelabelSound/RA/Atomic/StageEraseRun/Thms.lean) use the general comparison. Both retain their [previous statements](krishnaswami-atomic-erasure.md). |

For **already erased** syntax the comparison works for open regions,
arbitrary starting views and memory, even if the pool faults. Exits
correspond with the same bound names, result, main view and final memory.
The triples use identical pre- and postconditions in both directions.
Taking `MR := M'.restrict I.inclG.withView` makes `hM` reflexivity.
No typing, no-fault, stuttering or machine equivariance premise is needed here.

For **annotated** syntax the earlier erasure proof uses stuttering of
ghost steps and equivariance. Comparing outputs also uses fault freedom
of the annotated pool. Step 1 gets this from typing and uses
`RAV.overT_restrict_ghostIncl` for `hM`. The atomic stage uses
`SSA.RAV.Atomic.machW_restrict_ghostIncl`.

## Standard typing and frames

Use `SSA.RunOrder.Ref.CDerOn` with the lifted standard specifications.
Require valid action effects and exclude `eqEffectReg` and `eqEffectLab`
at flag `false`. Every heap in `Pre`, paired with empty auxiliary
resources and `Obs.obs ⊤ ∅`, must satisfy the input assertion in the
empty environment. The standard results impose no separate ban on
`roInv`. The atomic typing theorem does exclude it.

Start from `Join p g m` with the erasure of `p` in `Pre` and the
initial view current for `p`. Each exit has a representative fresh for
any requested finite set, preserving the frame `g`, with a view at
least as large as the initial view and an owned part satisfying the
lifted postcondition. In partial mode the lift uses `exitPost Q (Obs.obs ⊤ ∅)`.
In total mode the derivation must return `(obsA (thr 𝔸) [A] ⊤ ∅).star Q`
and the lift uses `exitPostT Q`. The precondition and postcondition lifts
of `over` and `overT` agree by definition.

The [worked Lean client](../../../tests/ssa/krishnaswami/RelabelSound.lean)
uses Krishnaswami’s `prog1`. The parent allocates a cell, the child writes
1, and the parent joins, reads and frees the cell. The client proves the
two triples, equal outputs, and absence of faults, divergence and deadlock
on the physical machine for every initial memory and view.

## Erased trees without a machine parameter

In the source, `lean/SSA/SC/Conc/EraseAct.lean` replaces
`lean/SSA/RA/Atomic/EraseAct.lean`. The tree equation requires no
machine. Relabelling embeds the base actions by the left injection,
leaving the arguments and responses unchanged.

```lean
module
import Silmaril.SSA.KrishnaswamiRelabelSound.Conc.EraseAct.Thms

namespace SSA.RelabelSound
open Nom SepAlg Designated.Ref

example {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
    {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Interpretation 𝔸 𝒟 W}
    (T : ThrModel I 𝒩) {Γ : Ctx S} {l : S.LTy} (e : Designated.ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) :
    SSA.Tree.relabel₀ I.inclG ghostIncl_retBij (e.den₀ T γ) = e.tree T γ :=
  ETm.relabel_den₀_reg e γ

end SSA.RelabelSound
```

The [generic inclusion](../../../Silmaril/SSA/KrishnaswamiRelabelSound/Thread/Relabel/Thms.lean)
is available independently of stage soundness. The [SC header](../../../Silmaril/SSA/KrishnaswamiRelabelSound/Conc/EraseAct/Thms.lean)
proves `ghostIncl_eq` by reflexivity and re-exports the original recursion
and its lemmas. Consequently this SC import also exposes historical RA
headers. As in the [earlier layer split](krishnaswami-message.md#choose-a-layer-import),
Silmaril preserves access to declarations without imposing the source’s
module exclusions. `ETm.prelab_den₀` belongs to the RA comparison.
The [ghost extension](../../../Silmaril/SSA/KrishnaswamiRelabelSound/RA/Ghost/Thms.lean)
exports `RAV.Over.restrict_machT`. `SSA.RAV.Over.rSafeD_ghost_iff` stays
in [atomic relabelling](../../../Silmaril/SSA/KrishnaswamiRelabelSound/RA/Atomic/RelabelSound/Thms.lean).

## What the revision settles

See `notes/concurrent/ra/cas.md` §5.3 (R4) and §8.2 item 12(d),
`notes/concurrent/signature-proposal.md` §1.7 (B6c, rows 15–16),
and the inventories in `notes/concurrent/ra/README.md` and
`notes/concurrent/lean.md`. Step 1 previously stopped on the machine
with ghost steps. This revision finishes the standard instance.
The following limits concern Krishnaswami’s statements at this pin.

- The atomic stage obtains a **partial** triple from either typing mode.
  The general equivalence can transfer a total triple already supplied.
- The closed typed theorem on a nonstandard base overlay’s machine and
  the corresponding SC theorem on `I.mach` are unstated. Moving the tree
  into SC does not identify `den₀` with a direct interpretation of the
  erased λ_lab language over the base actions.
- The output equation compares one program to its own erasure. The pin
  does not state an equation between two erased programs on either
  physical machine. Ordinary output equality alone does not compare deadlocks.

## Reproduce the checks

This release extends [the two pool orders](krishnaswami-pool-orders.md)
at `4173ea21042244647d00d42c434f76529d35dc65`. The intermediate
`82249052880d07eb4691bd2e97a2c4e9e61f5a89` has the same Lean tree.
For the 27 names in the table, replace the leading `SSA.` by
`SSA.RelabelSound.` or use the listed kernel name. The original atomic
specializations remain available under `SSA.Designated.ETm`.
Silmaril uses the [model compatibility equations](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Compatibility/Model/Thms.lean)
to apply the standard triples to `r.erased.tree` in place of `r.er.den`.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRelabelSound.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRelabelSound.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/RelabelSound.lean
node tests/ssa/krishnaswami/check_docs.cjs
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 812 KrishnaswamiRelabelSound \
  KrishnaswamiPoolOrders KrishnaswamiAtomicErasure KrishnaswamiRunOrder KrishnaswamiInterpErasure KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
