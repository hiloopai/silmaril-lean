# Neel Krishnaswami’s atomic run triples and SC pool laws

**Neel Krishnaswami** wrote *ssa-v2* and the proofs in this release.
Silmaril publishes them with his permission at
`1437ced5a34f59ff638b18c8e1dd785e2d748ac7`. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
`80df7eaef18731316a51ccf036a32b6eb662b033` pin and third-party credits.
Silmaril supplied the public headers, clients and comparison.

For the next step, see [the typed CAS program and contextual SC equations](krishnaswami-pool-contexts.md).

## A closed program on the atomic machine

Import [RA.Atomic.StageSound.Thms](../../../Silmaril/SSA/KrishnaswamiRunTriples/RA/Atomic/StageSound/Thms.lean).
The following theorems are in `SSA.Designated.RAV.Atomic`. All take a
closed region with an arrow exit and a heap precondition. Each heap in
it must satisfy the typing precondition with empty cells, empty thread
resources and obligation token `obs ⊤ ∅`.

| Starting evidence | Theorem | Other premises |
| --- | --- | --- |
| Region validity for `aPart` | `aPart_run_triple` | Nonempty formula type |
| Typing with `aSpecs T app happ` | `CDerOn.run_triple_atomic` | Equivariant family application, nonempty formula type and the three rule exclusions below |
| Typing with `aSpecs` at `iThr` | `CDerOn.run_triple_inst` | The same rule exclusions |

The derivation is in `SSA.Lockset.Ref.CDerOn`. At flag `false` the
allowed rules exclude `roInv`, `eqEffectReg` and `eqEffectLab`.
The proof uses [typing validity](krishnaswami-stage-sound.md#from-typing-to-stage-validity),
which specializes [B5a](krishnaswami-stage-ops.md#which-safety-theorem-applies)
to the [operation specifications](krishnaswami-op-specs.md).

The conclusion is an [RA run triple](../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Defs.lean)
on `machW`, including the observation step. Start with any current
history part erasing into the heap precondition and any compatible
frame. No run faults. For every exit and every finite set of names
to avoid, the same nominal outcome has a representative with fresh
bound names, a view above the initial view and the **original frame**.
Inside the remaining memory, `plusW` witnesses a main-thread part
current at the final view. Its erasure satisfies the exit assertion
at some final lockset. The view need not be current for the entire
remaining memory. Both typing modes give this partial triple.
Termination and absence of deadlock are outside its conclusion.

The [checked client](../../../tests/ssa/krishnaswami/RunTriples.lean)
instantiates the heap precondition with a singleton and extracts
fault freedom with an arbitrary frame. Two results explain how the frame survives.

- [`SSA.RAV.Good.exits_frame`](../../../Silmaril/SSA/KrishnaswamiRunTriples/RA/WorldExit/Thms.lean)
  uses equivariance, W1 for the parts, view growth and monotonicity of
  both posts in known names. The exit splits into a main part, a
  remainder and the original frame. `rSafeX_exits_frame` starts from
  the world invariant with empty handles and locks. `rSafeD_exits_frame`
  specializes to the world without extra clauses.
- [`SSA.Designated.Ref.xPart_run`](../../../Silmaril/SSA/KrishnaswamiRunTriples/RA/SafetyXRun/Thms.lean)
  uses an erasure, two machines related by `Beside`, an extended
  world and its invariant with empty reserve. `raPart_run_triple`
  specializes to a machine over an SC model.

Silmaril’s [physical memory and SC bridge](comparisons/mixed-sc-bounds.md#from-the-stage-to-physical-memory)
is a separate development.

## SC pool equality on runs

For tree rules that take validity on runs at both endpoints, see
[Krishnaswami’s later join, detach, lock and read-only laws](comparisons/krishnaswami-law-runs.md).

`PoolEqAtR` compares possible outcomes and stuckness in both
directions at each admissible environment, part and set of known
names. The generic results require W1, equivariance, no invention,
local actions and `step a w ≠ some ∅` for every action and state.
The [standard heap model](../../../Silmaril/SSA/KrishnaswamiRunTriples/Std/EqPoolRLaws/Thms.lean)
discharges these conditions.

| Scope | Public theorem | Further conditions |
| --- | --- | --- |
| Whole derivation at equation flag `false` | [`SSA.Lockset.Ref.CDerOn.eq_sound_poolR_inner`](../../../Silmaril/SSA/KrishnaswamiRunTriples/Conc/EqTEqPoolR/Thms.lean) | Valid ordinary specifications lifted to the calculus, `ActValid` and axioms sound for equality at a type. Any rule set. The region specialization `poolEqAtR_inner` includes both endpoint validities. |
| Read-only laws | [`SSA.Designated.SC.PoolEqAtR.discard`, `duplicate`, `commuteRo`](../../../Silmaril/SSA/KrishnaswamiRunTriples/Conc/EqPoolRLaw/Thms.lean) | Valid endpoints and `CRoReg` for each moved computation. Discard also needs total validity. |
| One law at flag `true` | `SSA.Designated.Ref.poolEqAtR_law` | Valid endpoints, pool-sound axioms, [fourteen thread and lock laws](../../../Silmaril/SSA/KrishnaswamiRunTriples/Thread/PoolLawGoalsR/Thms.lean) and `¬ IsAcquireAcquire s s'`. |

`CRoReg` tests the first segment under every frame. It requires nominal
agreement with divergence or a fixed return and requires every segment
end to be an exit. Merely leaving the heap unchanged is insufficient.
The flag-`true` result excludes the syntactic double-acquisition swap.
It gives no general congruence theorem for derivations using thread
laws. See the [acquisition counterexample and guard](comparisons/run-order-d5ca7124.md#which-laws-can-i-reuse).

The following client reverses the equation between allocation, read
and free of a cell initialized to 7 and an immediate return of 7.

```lean
module
import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms

namespace SSA.Designated.SC.Std

example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] :
    PoolEqAtR exit7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) := by
  intro γ q hq D hγ hp
  obtain ⟨hf, hb⟩ := prog3_poolR_proved.2.2 γ q hq D hγ hp
  exact ⟨hb, hf⟩

end SSA.Designated.SC.Std
```

## Source correspondence and verification

The [path table](delta-run-triples.tsv) records the three commits since
[stage validity](krishnaswami-stage-sound.md). `d8b10ee` adds the SC
proofs. `a736590` adds the RA proofs and moves `ViewGrows` and
`Over.viewGrows` to `RA/Over`. The
[corresponding import](../../../Silmaril/SSA/KrishnaswamiRunTriples/RA/Over/Thms.lean)
re-exports both existing declarations. `1437ced` removes
`aSafe_old_of_rSafeD`. Its historical name
`SSA.RAV.Atomic.Protocols.aSafe_old_of_rSafeD` remains available.
No existing declaration was replaced.

Use the exact [record entries](erasure-records.tsv), then the longest
component prefix in the [name table](run-triples-names.tsv), then
[earlier mappings](krishnaswami-stage-sound.md#source-correspondence-and-verification).
The Lean tree is `0e210b043b4377edbd47f6389309b86a5a50bb68` and the
notes tree is `98cedd66d5270c5fb00d5811cb266c021c37ecbc`.

The comparison covers 787 imports, 20,308 public types including
12,491 explicit theorems, and 3,016 non-proof values. It checks
structural or kernel definitional equality after name and record
conversion. Earlier proofs of unchanged statements remain in use.
The comparison excludes proof-term identity and generated helpers.
Three parser descriptors are tested through notation.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRunTriples.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRunTriples.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/RunTriples.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 793 \
  KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
