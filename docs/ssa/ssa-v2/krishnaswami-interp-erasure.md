# Neel Krishnaswami’s erasure over an interpretation

**Neel Krishnaswami** wrote *ssa-v2* and its erasure proofs. Silmaril
publishes B6a with permission at `69b13850639d9ae365ce4f883ed3627b6c9ebc0f`.
See the [notice and third-party credits](../../../NOTICES/KrishnaswamiSSA/README.md)
for the original `80df7eaef18731316a51ccf036a32b6eb662b033` release.
Silmaril added the specialization lemmas and clients.

**You can erase a concurrent term and interpret its tree without
constructing a machine.** Supply an `Interpretation` of the base
signature and a `ThrModel` over it. The atomic stage provides precisely
these data. Its CAS and allocation operations survive erasure.

For the next revision see [standard pool equations on runs](krishnaswami-run-order.md).

## Try it on the CAS program

```lean
module
import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms
import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageExample.Thms

namespace SSA.Designated.RAV.Atomic

open _root_.SSA.Designated.Ref
open _root_.SSA.RAV.Atomic
open scoped ProdAlg

example : PErases (interp ℕ (Counting.IFam ℕ)).IsGhost
    (St.init (Tree.forget ((casOnce (𝔸 := ℕ)).den PUnit.unit)))
    (St.init ((casOnce (𝔸 := ℕ)).erased.tree (iThr ℕ) PUnit.unit)) :=
  CTm.perases_erased (casOnce (𝔸 := ℕ)) PUnit.unit

end SSA.Designated.RAV.Atomic
```

The [client](../../../tests/ssa/krishnaswami/InterpErasure.lean) also
checks the exact syntax of the erased program for any infinite type
of names with decidable equality. In this example the three actions
remain in order and the exit returns the CAS result.

## What the bridge proves

`notes/concurrent/signature-proposal.md` §1.7 (B6a),
`notes/concurrent/ghost.md` and `notes/concurrent/bridge.md` describe
the change. The public modules below correspond to the indicated paths
under `lean/SSA/`. Names are relative to `SSA.Designated`.

| Source and public header | Result |
| --- | --- |
| [`Generic/Calculus/Sig/ModelInterp`](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Sig/ModelInterp/Thms.lean) | `Ref.Interpretation.interpExt` extends a signature interpretation with supplied effectful operations into an indexed Elgot Freyd category. `interpP_lift_envOf` relates pure values across the environment conversion. |
| [`SC/Conc/Erase`](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Conc/Erase/Thms.lean) | `Ref.CTm.erased` gives total erasure on computational variables. An `observe` binder disappears. Renaming and computational substitution commute with erasure. Ghost substitution leaves it unchanged. `erase_eq_erased_toL` recovers partial erasure into λ_lab. |
| [`SC/Conc/EraseDen`](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Conc/EraseDen/Thms.lean) | `Ref.CTm.den_erased` compares the formula-forgotten tree with `ETm.tree` of the erased syntax at the computational environment. For labels it compares each argument. `den_erased_reg` and `perases_erased` specialize to a region and its initial pool. |
| [`SC/Conc/EraseLab`](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Conc/EraseLab/Thms.lean) | `ETm.tree_toLab` gives the relation with λ_lab in the category of thread trees. `SC.LabTreeRel.unique` and λ_lab soundness yield `ETm.tree_eq_of_toLab` for provably equal translations. |
| [`RA/EraseTyped`](../../../Silmaril/SSA/KrishnaswamiInterpErasure/RA/EraseTyped/Thms.lean) | Reuses the typed RA results and imports the generalized theorem for initial pools from SC. |

The erasure theorems are for terms indexed by their variable, label
and result types. They require no derivation, validity, termination or
nonblocking premise. `Interpretation.IsGhost` selects observations.
`PErases` relates pools. Equality of operational outcomes still needs
a machine and the hypotheses of the relevant stuttering and safety
theorem. For the original CAS program, see the separate
[run guarantee](krishnaswami-pool-contexts.md#what-can-the-cas-program-return).
For what a thread can see when it regains a whole token, see
[atomic visibility along initialized RA runs](comparisons/atomic-visibility.md).

## Migration and verification

Keep the old fields on code already using a `Model`. These
[Silmaril lemmas](../../../Silmaril/SSA/KrishnaswamiInterpErasure/Compatibility/Model/Thms.lean)
show definitional agreement on the model’s underlying interpretation.

| Old model API | Interpretation API | Equality at a model |
| --- | --- | --- |
| `t.er` | `t.erased` | `Ref.CTm.erased_eq_er` |
| `e.den T` | `e.tree T` | `ETm.tree_eq_den` |
| `T.interp` | `T.labInterp` | `Ref.ThrModel.labInterp_eq_interp` |

The [delta](delta-interp-erasure.tsv) covers three commits since
[`3548d460`](krishnaswami-pool-laws-r.md#source-correspondence-and-verification).
`160b170` and `7962d9f` change notes only. `69b1385` generalizes
four files and moves `CTm.perases_er` from RA to SC. Eight source
names move from `Model` to `Interpretation`. All earlier headers
remain available. B6a leaves the pool law table and the standard
equation judgement unchanged.

Use the [record entries](erasure-records.tsv), then the longest matching
component prefix in the [new names](interp-erasure-names.tsv), then the
previous mappings. The Lean tree is `5e0ef67489720ce8763099f9f8f6d30e75e6df90`
and the notes tree is `43ba81a0fbc1c885e257c5f5ef035d8e2a60628b`.
The 52 generalized public declarations include the eight renamed
ones. The comparison covers all 803 imports, 20,418 public types
(12,578 explicit theorems) and 3,031 non-proof values by structure
or kernel definitional equality after name and record conversion.
It excludes proof-term identity and generated helpers. Three parser
descriptors are exercised through notation.

The transitive audit of 113,110 local constants, including earlier
releases and private proof dependencies, reached only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiInterpErasure.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiInterpErasure.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/InterpErasure.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 809 \
  KrishnaswamiInterpErasure KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
