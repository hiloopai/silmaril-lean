# Neel Krishnaswami’s erasure theorem for the atomic stage

**Neel Krishnaswami** wrote *ssa-v2* and its Lean proofs. Silmaril publishes
the [atomic erasure release](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/Thms.lean)
with his permission at `689b6d0ecb6b53ec173fd19382d91d3a749f3f63`.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.

**An erased CAS program can run on the release/acquire machine whose
signature has no ghost operation.** From any initial memory and view
Krishnaswami’s example cannot fault. Every exit returns either the unit
alternative or the value 1. Silmaril’s
[`casOnce_outR_eq_erased`](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/Compatibility/CAS/Thms.lean)
also equates the ordinary scheduler outputs of the two programs. Its proof
uses the annotated program’s triple to discharge the no-fault premise.

See [the two pool orders](krishnaswami-pool-orders.md) for the subsequent
changes to names and specification parameters.
The [RA typing release at `2cf150ea`](krishnaswami-lift-ra.md) gives
the stage derivation and erased triples under the revised rules.

## Try the executable theorem

```lean
module
import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageExample.Thms

namespace SSA.RunOrder.RAV.Atomic

open SSA.RAV SSA.RAV.Atomic
open SSA.Designated.RAV.Atomic (casOnce iThr interp)
open scoped ProdAlg

example (m : Mem ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (SSA.RAV.Atomic.mach ℕ)
      (St.init ((casOnce (𝔸 := ℕ)).erased.den₀ (iThr ℕ)
        ((interp ℕ (Counting.IFam ℕ)).cenv .nil PUnit.unit)), Views.init V) m :=
  (casOnce_er_returns m V).1

end SSA.RunOrder.RAV.Atomic
```

The [public client](../../../tests/ssa/krishnaswami/AtomicErasure.lean)
checks fault freedom, extracts the value on the left branch, and compares
outputs. These are bounds on possible exits. They do not assert that either
branch is reachable or that every execution terminates.

## What changes when the ghost action is removed?

There are two steps. First erase the annotation while keeping the
machine `machW`. Then interpret the erased syntax on `SSA.RAV.Atomic.mach`,
which has only the physical actions. The second comparison works even if
the erased program faults. The first comparison of outputs needs fault
freedom of the original program.

The paths below are under `lean/SSA/RA/`. Here `ETm` means
`SSA.Designated.ETm` and `Atomic` means `SSA.RunOrder.RAV.Atomic`.

| Source | Public proof and scope |
| --- | --- |
| [Atomic/EraseAct](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/RA/Atomic/EraseAct/Thms.lean) | `ETm.den₀` builds a tree over the base actions. `relabel_den₀` recovers `ETm.tree` by inclusion, for each exit of a label and directly for a region. `supports_den₀` and `prelab_den₀` give support and the initial pool comparison. This uses an interpretation and a thread model. No SC machine is required. |
| [RelabelPool](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/RA/RelabelPool/Thms.lean) | `SSA.RAV.RPoolTripleV.erases` and `RPoolTripleTotalV.erases` transfer an existing triple along `PErases` for any equivariant machine satisfying `RStutters`. A successful ghost step preserves memory and view and introduces no names. A defined ghost step has a response. The total proof also excludes divergence and deadlock. |
| [EraseTyped](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/RA/EraseTyped/Thms.lean) | The two `SSA.RunOrder.RAV.Over` specializations use the general triple proofs. The historical `SSA.RAV.Over` results retain their original proofs. |
| [Atomic/StageEraseRun](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/RA/Atomic/StageEraseRun/Thms.lean) | For an already erased region, `ETm.outR_den₀`, `faults_den₀_iff`, `exitsV_den₀_iff` and `poolTripleV_den₀_iff` compare the two machines. For an annotated region, `Atomic.CTm.outR_er_mach` uses fault freedom to give equal ordinary outputs and fault freedom after both steps. |
| [Atomic/StageExample](../../../Silmaril/SSA/KrishnaswamiAtomicErasure/RA/Atomic/StageExample/Thms.lean) | `Atomic.casOnce_er_run` applies `CDerOn.run_triple_er_inst` to the revised CAS derivation. `returns_of_triple` extracts the branch constraint from either framed triple, giving `casOnce_returns` and `casOnce_er_returns`. |

## Applying the typed theorem

`SSA.RunOrder.RAV.Atomic.CDerOn.run_triple_er_mach` takes a closed
region derivation over `aSpecs`, an equivariant family of assertions and
a nonempty formula type. The typing rules at flag `false` must exclude
`roInv`, `eqEffectReg` and `eqEffectLab`. Every input heap in the chosen
precondition must satisfy the annotation with empty auxiliary resources
and initial observations.

Start at a view current for the owned part and adjoin any compatible
frame. No run faults. Every exit has a representative fresh for any
specified finite set, with the frame intact, a view at least as large
as the initial view, and the lifted postcondition on the owned part.
Either typing mode yields a **partial** triple here. The general theorem
about total triples transfers a totality proof only when one already
exists. These results concern ordinary RA output.

## Revision and verification

The two commits after [the switch](krishnaswami-run-order.md) have the
same Lean tree. `43e089b` adds the stage theorems. Decision 70 in
`notes/lab-assertions-fork.md` keeps `Ref.Model` and `Ref.Interpretation`
and closes the split without the proposed B6b machine parameter.
See also `notes/concurrent/signature-proposal.md` §1.7 and
`notes/concurrent/ra/cas.md` §8.2. The [B6a guide](krishnaswami-interp-erasure.md)
explains the shared spellings `CTm.erased` and `ETm.tree`.

The [file delta](delta-atomic-erasure.tsv) and
[name table](atomic-erasure-names.tsv) extend earlier releases. Use the
longest matching new prefix first. Of 20,431 public types, 28 are new
and four have new proofs with separate public targets. The other
20,399 targets are shared. All 802 imports, 12,591 explicit theorem
types and 3,033 non-proof values are covered. The kernel comparison
allows definitional equality and excludes proof-term identity. The
transitive audit allows only `propext`, `Classical.choice` and `Quot.sound`.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiAtomicErasure.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiAtomicErasure.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/AtomicErasure.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 811 \
  KrishnaswamiAtomicErasure KrishnaswamiRunOrder KrishnaswamiInterpErasure KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
