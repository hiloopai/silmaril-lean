# Total safety at parts with a fitting start

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md) authored
the SSA-v2 definitions and proofs in the versioned namespaces below. His SC
hereditary interpretation of total safety now admits a supported tree at a
part with no fitting start. This makes read-only strengthening valid even
for a precondition mixing possible and impossible inputs.
See [total read-only typing on SC runs](krishnaswami-ro-tot-sc.md) for the later calculus rule.

## Which interpretation to use

| Namespace | Meaning |
| --- | --- |
| `SSA.SC.Pool.TotBelow`, `SSA.Ref.scTotBelow` | T↓, a pointwise upper witness in the original total relation. Unchanged. |
| `SSA.SC.Pool.TotCl`, `SSA.Ref.scTotCl` | [Earlier T⇓](krishnaswami-total-closures.md). Every stage requires a smaller rank. |
| `SSA.V5f8fd950.SC.Pool.TotCl`, `SSA.V5f8fd950.Ref.scTotCl` | Guarded T⇓. Use these relations with either version of the read-only theorems. |
| `SSA.V99f14096.Ref` | The three revised inference theorems. They share the guarded semantics. |
| `SSA.StartedTotal` | Independent Silmaril comparisons of the two versions of T⇓. |

```lean
import Silmaril.SSA.KrishnaswamiStartedTotal.Thms

#check SSA.V5f8fd950.SC.Pool.totClO_iff
#check SSA.V5f8fd950.SC.Pool.TotCl.hasStart
#check SSA.V99f14096.Ref.scTotCl_roInvAtR
#check SSA.StartedTotal.validReg_of_legacy
```

The [declaration map](started-total-names.tsv) gives individual public
imports and 98 declarations with their revisions, including the three
intermediate signatures. Unchanged helpers retain their existing owners,
including `SSA.Pool.HasStart`, `SSA.Vf103e7f4.SC.Pool.HasStart.of_join`,
`SSA.SC.Pool.TotClBelow`, `ThrPost` and `Awaited`.

## Where the guard matters

A start is a known, fitting one-thread configuration beside some environment,
possibly with more names. It says nothing about whether the thread can step.
At **every recursive stage**, `TotClO` requires validity on runs. If a start
exists it also requires a total step or replacement of a prefix under a
supported continuation, using a smaller ordinal. Without a start, the exact
requirement is support of the tree by the known names.

| Question | Where to look under `SSA.V5f8fd950` |
| --- | --- |
| How do I reason by cases? | `SC.Pool.TotCl.unfold` needs a start. `TotCl.induction` has a no-start case. `totCl_iff_of_not_hasStart` reduces that case to support. |
| Can continuations ignore impossible results? | `SC.Pool.TotCl.hasStart` restricts the **return** post to parts admitting a start, leaving the stop post intact. It uses `TotCl.bind`, a name-monotone return post and the model laws. |
| Could no-start justify a thread on a real run? | `SC.Pool.HasStart.of_thr` derives a start from pool knowledge, fit and membership. `StageCl.unfold_of_not_atBelow` uses it to expose a smaller step. |
| What about divergence and deadlock? | `SC.Pool.TotCl.not_divAt` excludes autonomous divergence after finite observer interaction at a named, fitting start with a compatible stop post. `TotCl.run_tripleTotal` and `Ref.scTotCl_run_tripleTotal` prove framed safety, no divergence and no blocking for the closed scheduler. |
| How do I use the calculus laws? | `Ref.scTotClSafety` and `Ref.scRunsTotClSafety` package them. `SC.CEqRegRuns.totCl` transports validity from right to left. |

The run proofs use W1, persistent actions, equivariance, no invention and
equivariance of formula satisfaction. The closed total triple also excludes
blocking machine actions and requires the empty final lockset. The region
theorem uses local actions to obtain persistence and an exit token
`obs(⊤, ∅)`. The local-tree result `TotCl.safeDTot_of_local` needs a
fitting start and yields name-bounded posts, without preserving the original
return contract.

## Read-only strengthening

For validity of `r` with input `P` and exit type `L`, the new input is
`(P ∧ F') ∗ F` and the exit type is `((L ∧ F') ∗ F).seq φ`. **Every exit
of L must ignore the lockset.** The invariant `F'`, frame `F` and effect
`φ` are arbitrary.

* `scTotCl_roInv_of_ends` needs W1 and comparison with a return only at
  fitting parts of `P`. A fitting composite would give a fitting subpart by
  `HasStart.of_join`. At an impossible subpart the original validity gives
  support, enough for the composite.
* `scTotCl_roInv` assumes the return-or-bottom comparison at every admitted
  input and reservation covering the environment and part. Equivariance,
  no invention, W1 and locality rule out the bottom alternative where there
  is a start.
* `scTotCl_roInvAtR` takes the actual run-effect judgement and `δ.ro`.
  All three in `SSA.V5f8fd950.Ref` still require starts everywhere.
  Use `SSA.V99f14096.Ref` to omit that premise. The pointwise
  `SSA.Ref.scTotBelow_roInvAtR` still requires it.

## Independent comparisons and clients

`SSA.StartedTotal.stage_of_legacy` preserves the entire contract at the
**same ordinal**. `of_legacy`, `validAt_of_legacy` and `validReg_of_legacy`
lift this inclusion. `stage_zero_iff` characterizes rank zero by absence
of a start together with support.

* [Mixed inputs](../../../tests/ssa/started-total/Client.lean) applies the
  new inference to the [standard lock example](comparisons/no-start-ro.md).
  The right branch fits and returns. The left branch's free lock would
  reserve an incompatible lock at the same name. `Client.strict` accepts
  **the same strengthened region contract** rejected by both earlier
  closures. Strictness comes from the impossible input. This leaves open
  separation at a single fitting standard part and the proposed
  counterexample to guarding only the outer precondition.
* **Fork/join (G1).** In Krishnaswami's `notes/concurrent/total-runs.md`
  §10.5 at `25ea5482`, the exit `L` requires a cell at `ℓ` with arbitrary
  contents (`ℓ ↦ −`). It ignores the lockset. The obligation token can go
  in the rule's frame `F` because the independence test applies to `L`
  before framing.

  The [Silmaril client](../../../tests/ssa/started-total/ForkJoin.lean)
  uses a stronger exit. It includes `obs(⊤, ∅)` alongside the cell even
  before strengthening, so it fixes the empty lockset. The independent
  [pointwise proof](comparisons/total-closure-bounds.md#two-standard-heap-programs)
  uses fitting starts and the absence of held locks at entry.
  `ForkJoin.guarded` lifts that result to guarded hereditary validity.
  `ForkJoin.scheduled` gives a total scheduler triple on each singleton
  heap, with the original zero cell and any compatible frame. The existing
  `SSA.RunEffects.TotalInvariant.ends` exhibits a completed pool run.

## Source and boundary

The [source hashes](delta-started-total.tsv) cover the amended notes,
changed files and the unchanged files whose declarations use the new closure.

| Author revision | Scope |
| --- | --- |
| `e274cab7fdcc7258dbd1e2fc2fb546ba56e51269` → `9861e44c2b473c1107046546ba729d2a77bc1f43` | Baseline and intervening generic sequence work, outside this overlay. |
| `5f8fd95005f04ba6983abaffe609391fd9468fa3` | Guard at each stage. See `notes/concurrent/invariant-safety.md` §7.12 and `total-runs.md` §10.3. |
| `99f14096e27c6fdcb3898e42d8e423a952f399f2` | Revised read-only inference. See `notes/concurrent/total-runs.md` §10.5 and `syntax.md` §3.9. |
| `25ea548207a0332595ca5f20451eb4aef9db2073` | Notes only. In `notes/lab-assertions-fork.md` §9 after item 78 the amended interpretation of decision 76 is explicitly **not the owner's own decision**. |

At this pin, total `ro-inv` is an SC semantic inference. `CDer.roInv`
remains partial. The author's RA end theorems use the level interpretation,
which does not validate the proposed total rule. A rule-set restriction or
a new adequacy route would need separate justification. The independent
[native RA result](comparisons/native-ra-total.md) uses the earlier closure.
The inclusion above cannot transport that result to the larger closure.
This overlay covers the SC pool and calculus semantics through the inference
and end results. It leaves `Conc/TotClSound`, the standard specialization,
RA and all historical modules unchanged.

## Reproduce

```sh
topic=Silmaril.SSA.KrishnaswamiStartedTotal.Thms
make check CHECK_TARGETS="+$topic +Silmaril.SSA.NoStartRO.Example.Thms +Silmaril.SSA.TotalClosureBounds.Examples.Thms"
for client in Client ForkJoin; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/started-total/$client.lean"
done
lake env leanchecker --fresh "$topic"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 15 KrishnaswamiStartedTotal
python3 -B tests/ssa/started-total/check.py
```

For a direct comparison, build `SSA.SC.Thread.PoolLocalEnds`,
`SSA.SC.Conc.TotClEnd`, `SSA.SC.Conc.TotClSafety` and
`SSA.SC.Conc.TotClRo` in each pinned author project with Lean 4.34.0.
Pass `--source PATH --guard GUARD_LEAN_DIR --ro RO_LEAN_DIR` to the
[checker](../../../tests/ssa/started-total/check.py). Use `--bin DIR` for
an explicit author toolchain. The checker verifies the local Git ancestry,
blobs and transitive SSA build inputs. Without these arguments it checks
the recorded fingerprints and ownership locally.

The comparison covers 111 compiled types, definition bodies, the record
constructor, recursor, fields, recursive helper, equations and safety
matchers. It checks theorem proof scripts and forwarding separately from
kernel replay. Names follow the historical pool, designation, specification
and revised safety APIs. The two Mathlib versions elaborate finite-set
union with different names. Explicit unfolding of `TotClBelow` in
`totClO_iff` and `Machine.frameStop` in `TotCl.frame` prevents duplicate
equation lemmas for shared definitions.
Compiled proof-term identity across toolchains is not asserted.
