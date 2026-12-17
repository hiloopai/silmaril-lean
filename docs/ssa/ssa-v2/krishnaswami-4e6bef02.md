# Where can a name given by a probe come from?

An observer can collect tokens and use them to probe other entries.
[Neel Krishnaswami][notice] proves that after a run of `sdDark` and
any chain of fitting takes, **a final take from the pool side**
cannot disclose a protected name.
Silmaril’s [worked example][client] finds a pool step that must have
changed an observer-side table entry if a final probe discloses the name.

Use [`Silmaril.SSA.Krishnaswami4e6bef02.Thms`][root] for this edition
of *ssa-v2*. It includes the [preceding guarded merge][previous] and
the four families listed below. The [113-rule soundness results][sound]
retain their hypotheses. Full standard loop uniformity remains open.

## Choose the theorem

| If you need… | Use Krishnaswami’s… |
| --- | --- |
| The statement for one given run and any chain of fitting takes | [`SSA.V79f482db.SC.Pool.GivenChainOk`][s4] |
| The implication from partial equivariance with a known name | [`SSA.V12a1dcfa.SC.Pool.givenChainOk_of`][chain] |
| Proof of that equivariance and the earlier receipt theorem | [`SSA.V2d0080c6.SC.Pool.peOkKn` and `givenTakenOk`][pe] |
| The chain theorem without an extra equivariance premise | [`SSA.V77bedd6d.SC.Pool.givenChainOk`][guard] |
| The forward simulation case that resumes the rest at a result | [`SSA.V4e6bef02.SC.Pool.fwdMoveContOk`][guard] |

The [unknown-name version of partial equivariance is false][false].
The known-name theorem also requires the tree to be supported by
the initial reservation. It proves a property of the particular
run. Merely finding some run to the same exit would lose the
hypotheses on which side held an entry at each step.

## Locate the first table change

The [client][client] uses a refinement `LeR M sem Sp D₀ c c' p`
with `D₀ ⊆ D`. The model satisfies `PEHyp`. Start the pool of `c`
with the specified table, observer, thread, part and optional run
token. Require `Start`, `StopOk` and initial fit. A finite set `s`
supports the **comparison tree** `c'`, contains the thread ID and
covers the supports of the part and run token. Test a name `u ∈ D`
with `u ∉ s`.

1. Run `sdSys` to a state with side sets `PL` for locks and `PT`
   for thread entries. Initially both sets are empty.
2. Perform zero or more fitting acquisitions, destructions or joins
   as specified by `TakeChain`. Remove changed entries from the pool
   side at each take.
3. Make one more fitting move giving `u`. At the updated sides,
   [`TakesPool`][sides] permits collection of a result, acquisition
   or destruction of a lock in `PL`, or a join at an ID in `PT`.

**Conclusion.** There is a prefix of `sdDark u`, one pool step and
a suffix of `sdSys` reaching the state in step 1. At that pool step
a lock entry outside the then-current `PL` or a thread entry outside
the then-current `PT` changed. The entry existed before the change
and the support of its old part contained `u`.

The proof splits finite reachability at the first failure of
`StepDark u`. Observer moves are unrestricted. If the entire
prefix were dark, Krishnaswami’s chain theorem would exclude
`u` from the last label. The witness is **before the probes**.
It establishes neither uniqueness of the entry nor that its old
payload was copied verbatim into the final result. For concrete runs
see the [nonempty join chain][takes] and [two returning threads][return].

**Why the earlier E2 counterexample still works.** In Silmaril’s
[held-lock example][earlier], the pool releases lock 3. The observer
takes the lock, gets handle 1 and joins thread 1 to read name 4.
Thread 1 was already stopped at the start. Its table entry remained
unchanged until the join. In [`sdSys`][sides] only a pool step
changing that entry can put 1 in `PT`. Thus the final join fails
`TakesPool`. The chain theorem allows the observer to read this
initial payload.

## Why the edition matters

The [revision table][pins] records distinct Lean trees and intervening
notes. Counts refer to public names with source locations.

| Revision | Change | Names |
| --- | --- | ---: |
| `79f482db` | Introduce the chain, the round observer and the stage obligation. State the move test on the system transition. | 21,353 |
| `85664de6` | Retain the real label and its fit witness. Split the move into observer, rest thread and continuation cases. | 21,358 |
| `12a1dcfa` | Prove the chain statement from `PEOkKn`. | 21,367 |
| `e0e5f17e` | Transport a support, require agreement of renamings on previously known images and an empty rest outbox. | 21,368 |
| `c44d1a9d` | Compare heap products after deleting equal table slots. Track the phase by the presence of a rest thread. Require the real side to know the permanent names. | 21,369 |
| `2d0080c6` | Prove `peOkKn` and `givenTakenOk`. | 21,551 |
| `77bedd6d` | Prove `givenChainOk`. Add a disclosure test on inherited moves. | 21,552 |
| `4e6bef02` | Prove the continuation case of the forward simulation. | 21,570 |

For an inherited move, `CopyKept` and disjointness of the **renamed
real label’s** given names from the liberal free set are both required.
For a move of the rest taking from outside its own table, the
disclosure test uses the label at the **lazy result type**. Converting
the result can discard a name. The [guard comparison][guard] gives a
one-way implication from the earlier base obligation and a two-case
reduction using the proved continuation case.

`FwdRunOk` still asks for an invariant across rounds. It quantifies
over the one-step and one-move obligations of its own edition.
The three guards are needed by the move theorem. Establishing them
along the actual prefix, including fit when framing further takes,
remains work for the proof of the invariant.

## Later changes outside this import

| Lean revision | Result in Krishnaswami’s source |
| --- | --- |
| `e2a996fe` | The lazy observer marks only lock copies free in the private table. The displayed part changes when a held copy leaves the rest. |
| `15c66f83` | `fwdStepOk` proves the pool-step case for that observer. It does not cover steps of threads in the rest, which are observer moves here. |
| `0ec8184a` | `FwdAt.prodR` replaces `FwdAt.heap`. The real part is the product of the rest over the liberal part. Prove token inclusion and exclude unused stand-ins at the head of a node making no name. |
| `30ccd958` | Prove `fwdHeapInv`. Recover `HeapRel` from `FwdHyp` and the new `FwdAt`. Remove the requirement of fit after the move from `BackInvRestAt`. |

In the eighteenth pass of refinement §4.15, the notes at
`1eaa5edf` propose the product clause. The update at `93f8ff1b`
reports the heap proof. The model assumptions inside `FwdHeapInv`
are now `ValSwap`, equivariance of ownership and containment of
ownership in support. The invariant also takes the prophecy, pool,
table and backward relations, an empty rest table and the actual
product. These proofs apply to their respective revised systems.

At `cf4d4394` Krishnaswami proves `Move.take_frame` for an
acquisition, destruction, join or result collection. If the whole
fits at the start, the move has the same label and leaves the
frame in place. `RawChain.frame` gives a fitting `TakeChain`
from a chain on a part, for arbitrary initial sides. This settles
the framing question above. The notes at `5dec2032` and the
corresponding Lean development specify `S4Inv`. Krishnaswami
proves `fwdRunOk_of` from `S4KeepOk`. This last proposition
requires initialization and preservation of the invariant,
including the guards on a real transition.

At `f0941925ff744392f35ff862be1fee22e9cd6ad8`,
Krishnaswami proves the base and fork cases
of a rest-thread move. Seven remain at that pin. The inherited
moves have two conditional theorems, `fwdEnvERestOk` and
`fwdEnvOldOk`, each with two further obligations. In part 11
of the eighteenth pass at `aadc952f`, he describes two failures
with that version of `FwdAt`.

- `FeeAfterNodeOk` can fail when the liberal part holds a token
  at a lock made by the rest.
- `FwdEnvOldMakeOk` can fail when an old thread makes a name
  already used by the pool. Krishnaswami proposes excluding
  unused stand-ins from the keys and from every slot’s tokens.

These objections are in the manuscript. Neither refutes loop
uniformity. A further obligation after a move changing the heap
is **existence** of the lazy product. `HeapRel` tests products
already given. The stage invariant, the passage from the
recipient’s prefix to resumption and the guarded merge, and
the two infinite clauses remain separate obligations. See the
[finite derivability questions][finite] for the original base logic.

## Check the import

```bash
m=Silmaril.SSA.Krishnaswami4e6bef02.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms +Silmaril.SSA.GuardedLiberalJoin.Detach.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cumulative/Receipt.lean
lake env lean --run tests/ssa/cumulative/Closure.lean joint-4e6bef02
for order in probes-forward probes-reverse; do
  lake env lean --run tests/ssa/cumulative/MergeOwners.lean "$order"
done
lake env leanchecker --fresh "$m"
```

The [cumulative checks][checks] compare all eight inventories. At
the last revision they check 3,360 definition values, 228 rule
declarations and 415 further dependencies. The import exposes
3,383 theorem headers across 128 families. The
[negative control][negative] detects the changed move conditions.
The [ownership check][owners] also includes the independent orphan
and detach proofs. The [comparison limits][limits] distinguish
expression equivalence, proof replay and the scope of generated
declaration checks.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[client]: ../../../tests/ssa/cumulative/Receipt.lean
[root]: ../../../Silmaril/SSA/Krishnaswami4e6bef02/Thms.lean
[previous]: krishnaswami-eacde6ef.md
[sound]: krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers
[s4]: krishnaswami-forward-s4.md#chains-and-stages
[chain]: krishnaswami-forward-chain.md
[pe]: krishnaswami-pe-proved.md
[guard]: krishnaswami-forward-guard.md
[false]: krishnaswami-pe-known.md
[sides]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolSidesPE/Defs.lean
[earlier]: ../guides/ssa-round-disclosure.md#a-held-lock-hides-a-handle
[takes]: ../../../tests/ssa/forward-chain/Takes.lean
[return]: ../../../tests/ssa/forward-guard/Return.lean
[pins]: ../../../tests/ssa/cumulative/probe-pins.tsv
[finite]: current.md#remaining-proof-questions
[checks]: ../../../tests/ssa/cumulative/README.md
[negative]: ../../../tests/ssa/cumulative/README.md#does-the-earlier-move-condition-suffice
[owners]: ../../../tests/ssa/cumulative/README.md#which-copy-of-a-generated-equation-does-a-proof-use
[limits]: ../../../tests/ssa/cumulative/README.md#limits
