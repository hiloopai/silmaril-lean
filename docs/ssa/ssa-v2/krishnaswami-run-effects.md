# Neel Krishnaswami’s effects on SC runs

Import [`Silmaril.SSA.KrishnaswamiRunEffects.Thms`][api] to use
`SSA.SC.CEffRegR` and `SSA.SC.CEffLabR`. Each promise checks both
the program and the destination of every return. Decision 71 left the
read-only bound for multiple exits open. In §7.1 Krishnaswami chooses
one exit and value per input, common to all observers, or bottom.

**[Neel Krishnaswami][notice]** wrote the nine effect modules and
proofs indexed here, from *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7. The [source manifest](delta-run-effects.tsv) gives each file’s
SHA-256 and public import at `94785256fc1e5de0db30162f6e0627b0279c56d8`
(17 December 2026).

- The first three files originate at [`9ec707a6`](comparisons/fitting-effect-starts.md).
  See that comparison for §7.10 (L1–L6) and why an inhabited heap
  assertion can lack a fitting start. The files are unchanged at `4b7f6b5085ac930ff26a10957c82338f8e0799eb`.
- The first eight are unchanged from `8534662a670c931932688fa01a0e2080c3c3ea1b`.
- The ninth, `EffRBind`, adds nonblocking sequencing and the implication
  from determinacy under I0. The [name table](run-effects-names.tsv)
  gives all 152 declarations and 14 constructors, recursors and fields.
  Each source name resolves to the listed kernel constant.

Silmaril supplies the imports, [compatibility proofs][compat] and
[client][client]. The [original port][notice], [segment effects](krishnaswami-run-order.md),
[decision 71](run-effects.md) and [independent §7 implementation](reserved-effects.md)
remain available. This is a release of the SC **effect modules** at this pin.
The source derivation system still uses its earlier effect clause.

For inductive determinacy and the associated typing rules, see the
[SC and RA soundness release at `4b3f8f5b`](krishnaswami-det-runs.md).
It includes the comparison with the single-witness predicate used here.

## Which claims transfer?

Write `c ≤ d` for [`Pool.LeRet`](krishnaswami-pool-orders.md) at a part
and a finite name set `D`. It tests all five observations with no
principal stop. Below, pool names belong to `SSA.SC.Pool` and term
names to `SSA.SC`, unless qualified.

| Source module | Claim, entry point and premises |
| --- | --- |
| [EffR][pool] | `RoR` bounds the tree by a **single** return or by bottom. `DetR` uses a deterministic base tree lifted by `thrF`. Its support and the comparison may use `D ∪ s` for a finite witness `s`. `NbR` compares joint deadlock with bottom at the specified stop post. `UnitR.of_le` makes each tag a lower set. `nbR_iff` alone guarantees neither validity nor termination. |
| [EffREnd][end] | `LeRet.exists_end` reaches the exact return beside a quiet observer at a fitting start. `ret_unique`, `not_bot` and `mem_post` in the same namespace require `HasStart`. Without it, distinct returns can bound the same tree. `RoR.forget` uses support for the part and code. |
| [EffRSeq][seq] | `RoR.bind` needs a supported continuation, read-only behavior at an admitted return and validity of the composite. `NbR.fork` checks validity and nonblocking for each legal split and fresh ID, with the handle in the parent’s part. Both use W1, persistence, equivariance and no invention. |
| [EffRBind][bind] | `NbR.bind` requires a valid **nonblocking prefix**, a supported continuation that is nonblocking at every admitted result, and validity of the composite. `NbR.node` specializes it to an action. Both use the same machine laws as `RoR.bind` and allow arbitrary stop posts. `NbR.thrF` and `DetR.nbR` require I0. |
| [EffRSeg][seg] | `RoR.of_piSafe`, `DetR.of_piSafe` and `NbR.of_piSafe` migrate segment promises. All use segment safety and I0, which excludes machine steps returning `some ∅`. The first two also use the machine laws of `RoR.bind` and support of the owned state. The last needs a monotone stop post. |
| [EffRFrame][frame] | `RoR.frame` and `DetR.frame` use W1 and formula equivariance. `NbR.frame` also needs run validity with empty stop post. |
| [EffOrder][terms] | `ExitsAt` checks validity for the requested destination tag at **D**. `EffAtR` conjoins it with `UnitR`. `CEffRegR.of_le` and `CEffLabR.of_le` transfer each promise **to the lower term**, using W1. `CEffReg.toRuns` and `CEffLab.toRuns` require the segment safety and standard effect premises, including I0. |
| [EffOrderRules][rules] | Application, abstraction, products, framing and `of_eq` preserve the new clauses. `EffAtR.bind` and the two `slet` rules prove the read-only case. For other promised tags they take the **composite pool predicate** as a premise. |
| [Std/EffOrder][std] | `Std.CDerOn.effR_std` and `effLabR_std` migrate partial derivations excluding both `eqEffect` rules at flag `false`. `Std.effR_forkJoin_of_der` gives an immediate fork/join the sequential effect when **both** forms have such derivations. |

W1 is the support-union law for joined resources. W1, machine and
formula equivariance, I0 and support of the program by `D` suffice
for Krishnaswami’s `DetR.nbR`. Silmaril’s
`SSA.RunEffects.Reserved.nb_of_author_det` applies this theorem. Its conclusion
is about the pool. A typing with an extra `nb` promise also needs the
destination check. An outcome count alone cannot detect a blocked branch.

Silmaril's [stoup substitution rules][stoup] for partial typings
apply `NbR.bind` to the earlier rule. They take **no** effect of
the composite as a premise. Use `SSA.RunEffects.Reserved.Reg.slet_of_det_imp_ro`
or `Lab.slet_of_det_imp_ro` if each input promising `det` also
promises `ro`. This admits `nb` alone. The rules use W1, equivariance,
no invention and locality. I0 is unnecessary here. They leave
determinacy without read-only open. For feedback and transfer across
equations valid on runs, see the [independent typing rules](comparisons/run-effect-judgments.md).

For a [principal stop][stop], Silmaril’s
`SSA.RunEffects.Reserved.nb_stop` requires only validity for the chosen
stop post. That post need not be empty or monotone. Validity excludes
a faulty stop. A step can then remove the sole live thread.

## Stop after a child returns

Krishnaswami's [`NbR.bind`][bind] accepts a nonempty principal stop
post. In a fork, the child must leave the resource specified by the
handle when it stops. His [typed fork rule](comparisons/krishnaswami-effect-gen.md)
checks this for the child region. For a tree-level proof, import
[`Silmaril.SSA.RunEffects.ChildStop.Thms`](../../../Silmaril/SSA/RunEffects/ChildStop/Thms.lean).

| Silmaril rule in `SSA.SC.Pool` | How to use it |
| --- | --- |
| `NbR.stop hv` | Give validity of `Tree.stopT` for the chosen stop post. No machine laws are needed. |
| `ValidRuns.stopT mem` | Show that the owned part belongs to the stop post at every extension of the known names. |
| `NbR.bind_stop` | Give a valid, nonblocking prefix. Allow all its principal stops under the new post. Each supported return admitted by the prefix post must leave a part allowed to stop at that reservation and every extension. |
| `NbR.child_stop` | The prefix forbids principal stops. For each admitted, supported return, show that its part belongs to `sem Q` for the handle formula `Q`. |

The last two rules return validity and nonblocking of
`c.bind fun _ => Tree.stopT`. They use W1, persistence, machine and
formula equivariance, and no invention. The stop post may shrink on
other parts. The return post is arbitrary, so it can be empty or
universal as required by the next rule. The [client](../../../tests/ssa/run-effects/ChildStop.lean)
applies `NbR.child_stop` directly in `NbR.fork` at the fresh ID and
uses a shrinking stop post on the machine below. These examples require no I0.

```sh
lake build --wfail +Silmaril.SSA.RunEffects.ChildStop.Thms \
  +Silmaril.SSA.KrishnaswamiRunEffects.Blocking.Thms
lake env lean -DwarningAsError=true tests/ssa/run-effects/ChildStop.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffects.ChildStop.Thms
```

## Why I0 matters

Krishnaswami identified a blocked branch in §7.10 (L10) at
`3568018a128efd93f37f645baf815da429f49370`, a notes-only update.
Silmaril’s [formal counterexample][blocked] uses his predicates.
Two custom heap actions choose a branch and wait, respectively.

- The left branch returns without changing the heap. The right branch
  has no next step. `SSA.RunEffects.Blocking.oneOut_blocked` proves
  **one outcome and a blocked run** in every heap.
- `valid` gives run validity at every part and reservation.
  `det_not_nb` proves `DetR ∧ ¬ NbR` on the empty part for **every**
  reservation. A stationary observer witnesses deadlock after one step.
- The machine is equivariant, invents no names and satisfies locality.
  W1 holds on the heap. The empty formula semantics is equivariant.
  `wait_blocks` exhibits the failure of I0.

## Use a whole or shared lock

The [bridge][compat] proves `Admits.iff_hasStart`, `EffAtR.author_iff`,
`Reg.author_iff` and `Lab.author_iff` in `SSA.RunEffects.Reserved`.
No machine law is needed to identify these predicates. In either mode
the complete typing keeps its own safety triple.

```lean
module

import Silmaril.SSA.KrishnaswamiRunEffects.Thms

open SSA SSA.RunEffects.Example

example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    SSA.SC.CEffRegR (after (A := ℕ) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 :=
  RunEffects.Reserved.Example.author_nb_iff x hx hu
```

Every legal fraction satisfies the partial safety triple. For a proper
share, a stationary observer can hold the complement.
`Example.author_share_iff` permits exactly the effects with no tags.
The [client][client] also checks a derived write and a two-exit label
that forks and joins before returning through the right exit.
It sequences a whole acquisition with a receiving label and an
arbitrary nonblocking prefix with a stop at a nonempty post.

The same client uses [choice absorption on the standard heap](comparisons/run-cong-choice.md).
If `r ⊕ s = s` on runs at the required post, the equation gives
validity of `r` there and `r ≤ s`. Applying `CEffRegR.of_le` then
gives `r` every tag promised by `s`, even `det` without `ro`.

## Check the release

After translating historical names, all **166 public types** and
**14 definition values** agree with the pinned Lean 4.34 build.
Of these, 16 types and two values required kernel checks for
definitional equality. The comparison includes all 136 source theorem
statements. Theorem proofs are replayed in the destination kernel.
Generated matcher names and the internal proof terms can differ.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiRunEffects.Thms \
  +Silmaril.SSA.KrishnaswamiRunOrder.Std.Example.Thms \
  +Silmaril.SSA.Refinement.UniformSwap.Example.Thms \
  +Silmaril.SSA.RunCong.Choice.Std.Thms
awk -F '\t' 'BEGIN { print "module\nimport Silmaril.SSA.KrishnaswamiRunEffects.Thms" }
  NR > 1 { print "#guard ``" $1 " == `" $2 }' docs/ssa/ssa-v2/run-effects-names.tsv |
  lake env lean -DwarningAsError=true --stdin
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/AuthorEffects.lean
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRunEffects.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 9 KrishnaswamiRunEffects
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRunEffects.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

[stoup]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Sequencing/Thms.lean
[stop]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Stop/Thms.lean
[bind]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRBind/Thms.lean
[blocked]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Blocking/Thms.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thms.lean
[compat]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Compatibility/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/AuthorEffects.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffR/Thms.lean
[end]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Thms.lean
[seq]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRSeq/Thms.lean
[seg]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRSeg/Thms.lean
[frame]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffRFrame/Thms.lean
[terms]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Conc/EffOrder/Thms.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Conc/EffOrderRules/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Std/EffOrder/Thms.lean
