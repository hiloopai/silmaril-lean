# Neel Krishnaswami’s guarded observation and rules for pool runs

**Neel Krishnaswami** wrote *ssa-v2* and the original proofs. Silmaril
publishes them with his permission. This release uses
`899e2461a94d6d3108c5cbcc73d59fafacb5d69e` (16 December 2026).
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) credits the original
pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party work.
The [preceding calculus](krishnaswami-syntax.md) remains available.
The adapters, clients and comparison are Silmaril additions.

## Which observations are permitted?

Decision 68 adds a policy to
[`SSA.Guarded.Ref.Interpretation`](../../../Silmaril/SSA/KrishnaswamiGuarded/Ref/Model/Defs.lean).
At each environment where the framed precondition `liftA T (P.subst e) ∗ F`
is inhabited, the [typing and congruence rules](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/Rules/Thms.lean)
require both functionality of `P.fam γ` and `I.Observable A (P.fam γ)`.
No condition is imposed at an empty precondition. A policy of `True`
is the default. It discharges the second premise only.

The [observation client](../../../tests/ssa/krishnaswami/GuardedObserve.lean)
derives a partial typing with `CDerOn.observe` and proves its semantic
validity. The [subset calculus](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/MetaRules/Defs.lean)
reuses `SSA.Ref.CRuleD16` after checking the constructors in order.
The following [soundness results](../../../Silmaril/SSA/KrishnaswamiGuarded/Conc/Sound/Thms.lean)
use equivariance, no invention, W1, local actions, validity of the
specifications with their freshness flags and the effect generator laws.

| Result in `SSA.Guarded.Ref` | Further hypotheses and conclusion |
| --- | --- |
| `CDerOn.valid` | Disable `eqEffectReg` and `eqEffectLab` at flag `false`. A derivation in the subset calculus is valid. For equations this gives validity of both sides. |
| `CDer.valid` | For the full calculus supply an inner equality satisfying the laws, preservation of effects, determinacy soundness and uniformity. |
| `CDerOn.soundIn` | Supply a safety relation for each mode and equalities indexed by the flag. The enabled rules determine the premises on laws, determinacy, both uniformity conditions, read-only invariance, preservation of effects and transfer to SC. The conclusion uses the supplied safety and equality semantics. |

The [adapters](../../../Silmaril/SSA/KrishnaswamiGuarded/Compatibility/Thms.lean)
keep the designated flip and all value fields. Both round trips reduce to
identity when the original policy is supplied on the return trip.
The source `restate` and `Model.restrict` construct records with the default
policy. They do not transport an arbitrary restriction across a change of
state or signature. The policy is checked on the original interpretation
in the observation rule.

## Atomic protocols with a ghost step

A stage state pairs a heap with protocol cells. `NoCell` says membership
survives dropping all cells. It is a one-way implication. A family may test
for *absence* of cells. Functionality is a separate condition.

Here is the [policy client](../../../tests/ssa/krishnaswami/GuardedPolicy.lean).

```lean
module

import Silmaril.SSA.KrishnaswamiGuarded.Compatibility.Thms
import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms

/-! Install Neel Krishnaswami's cell-erasure condition as an observation policy. -/

namespace SSA

open Nom SepAlg RAV.Atomic
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {CellFamily : Type} [Nominal 𝔸 CellFamily]
  (I : Interpreted.Ref.Interpretation 𝔸 S (StW 𝔸 CellFamily))
  (A : S.Ty) (P : Fam 𝔸 (Ref.TyDen I.base A) (StW 𝔸 CellFamily))

example : (I.withObservable (fun _ => NoCell)).Observable A P ↔
    ∀ x w, w ∈ P.sat x → (w.1, emp) ∈ P.sat x := Iff.rfl

example : (I.withObservable (fun _ => NoCell)).forgetObservable = I :=
  I.forgetObservable_withObservable _

end SSA
```

The [stage machine](../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostStage/Defs.lean)
reads the erased heap with empty cells at a ghost step.
[`SSA.RAV.Atomic.aSafeW_observe`](../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostStage/Thms.lean)
requires a functional family satisfying `NoCell`, support of the node and
view, a subpart in the family at the chosen result, and continuation
safety with the same view and part at every larger set of names.
`aSafeW_not_faults` and `aSafeW_exits` have additional hypotheses,
including monotone memory posts.

- [Relabelling](../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/RelabelX/Thms.lean)
  uses a bijection on returns. `SSA.RAV.rSafeX_relabel_iff` also requires
  injectivity of the action map.
- [Ghost steps](../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostMach/Thms.lean)
  preserve the view and memory. The general results use W1 on the erased
  state algebra. Equivariance requires equivariant erasure and machines.
- [Safety with extra clauses](../../../Silmaril/SSA/KrishnaswamiGuarded/RA/Atomic/GhostWorld/Thms.lean)
  gives `rSafeX_ghost_iff`. The specialization `aSafeW_inW_iff` preserves
  and reflects protocol safety for a relabelled ghost-free stage tree.
- The [CAS client](../../../tests/ssa/krishnaswami/GuardedCAS.lean) applies
  `Protocols.ATriple.cas` followed by `Protocols.ATriple.inW`. It keeps
  the exchange inclusion at every view, the monotonicity, support and
  initial token premises, the old value on failure and the exchanged
  resource on success. This is a semantic triple. This pin has no new
  syntactic CAS rule or derivation soundness theorem for arbitrary
  exchange specifications.

## Sequencing, loops and no faults

The [loop client](../../../tests/ssa/krishnaswami/GuardedLoop.lean)
runs a handler after a loop. Both rules use W1, persistence of each
action, equivariance, no invention and equivariant interpretation of
formulas.

| Result in `SSA.Pool` | What the proof needs |
| --- | --- |
| [J4 `ValidRuns.bind`](../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolValidSeq/Thms.lean) | A valid first tree and a supported continuation valid from each supported result satisfying the intermediate post at any larger set of names. Both use the same stop post. |
| [J6 `ValidRuns.dagger`](../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolValidLoop/Thms.lean) | A supported body valid from the invariant, returning either the exit post or the invariant. The exit post grows with the name set. The initial argument is supported and satisfies the invariant. The proof passes through `ValidRuns.cutOff` with bottom at the bound. There is no termination premise or conclusion. |
| [O1 `ShowsLeS.sound_back`](../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolInvBack/Thms.lean) | A valid left tree, a comparison, a known and fitting pool, the stop test and soundness after replacing the thread on the right imply soundness of the original pool. |
| [O1 `ShowsLe.bind_left_poolLe`](../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolSeq/Thms.lean) | Support on both sides, a comparison of the first trees, a fitting start and soundness of the left pool suffice. `LeRev.bind_left_via_sound` still assumes safety of both composites to obtain `LeSRev`. |

The loop comparison adds finite coverage to `LoopHypFin` and carries
soundness at `BdrySound`. `AdvFSound` carries the invariant after a local
step. [`local_first_sound`](../../../Silmaril/SSA/KrishnaswamiGuarded/Thread/PoolLocalFirst/Thms.lean)
requires total safety (`Machine.SafeDTotRev` with the totality flag proved)
and locality of the prefix, and soundness of the starting pool.
The new boundary uses `sound` and `soundL` where the previous
`BdryD16` used `good` and `goodL`. Neither the
run rules nor the simulations identify run validity with tree safety.

## Source, imports and checks

The [path table](delta-guarded.tsv) covers nine commits since `146c6de8`.
Unchanged rows record new headers for unchanged source bytes. A dash
marks a path outside the import graph.

| Changes | Source under `lean/SSA/` |
| --- | --- |
| `2920f0f3` | `Generic/Calculus/Ref/Model`, `Generic/Calculus/Conc/`, `SC/Conc/`, `RA/SafetyStep` |
| `e2bac68`, `f89b858`, `7917882`, `899e2461` | `SC/Thread/Pool*`, including `PoolInvBack`, `PoolValidSeq` and `PoolValidLoop` |
| `a64d4f9`, `bbc677c`, `8582c04` | `RA/Atomic/{GhostMach,GhostWorld,GhostStage,RelabelX}` |
| `47bc92e` | Notes only. The proposed reorganization of signature designations is outside the Lean delta. |

The Lean tree is `5fcfbd2fde73d5d1630012b57e510ff5f88c5288`.
The notes tree is `7065c06746b2f43f04b3df9167f4433dc2683770`.
The [umbrella](../../../Silmaril/SSA/KrishnaswamiGuarded/Thms.lean)
imports the previous release and the Generic, Models, SC and RA layers.
Apply the longest matching component prefix in
[guarded-names.tsv](guarded-names.tsv) to the source name.
Otherwise use the [preceding lookup](krishnaswami-syntax.md#full-import-and-name-lookup).
The new field changes the record type, so declarations indexed by that
record use `SSA.Guarded`. New pool and machine
results extend `SSA.Pool` and `SSA.RAV` directly. Existing constants
and old SC aliases keep their meanings. The RA import also exposes
the five SC aliases for fault renaming and forgetting names that its
new dependencies require.

The comparison covers 727 source imports, 19,650 public types (11,966
explicit theorems) and 2,934 non-proof values. It checks expressions
structurally or by kernel definitional equality and excludes proof-term
identity. The audit includes private proofs of all historical releases.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiGuarded.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiGuarded.Thms
for t in Observe Policy CAS Loop; do
  lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Guarded$t.lean
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 732 \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked Krishnaswami599 \
  Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```

The [next release](krishnaswami-run-safety.md) interprets guarded typings
on pool runs and compares deadlocks through sequencing.
