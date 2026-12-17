# Liberal observer soundness and forward entry

[Neel Krishnaswami][notice] proves the **second half of (S5)** for
the sequentially consistent pool in *ssa-v2*, refinement §4.15, pass 16.
The liberal observer carries a second pool of old threads. The
merged pool beside the base observer can match the transitions
of the two pools.
At this revision (S3) has a revised entry proof. Its step and move
obligations and the full `Unif` argument remain open.

```lean
module

import Silmaril.SSA.KrishnaswamiLiberalSound.Thms

open SSA.Ve4af7af9.SC.Pool

#check LibJoinF
#check libJoinF_start
#check libJoinF_move
#check libJoinF_live_inf
#check libJoinF_inf
#check FwdAt
#check fwdStartOk
```

## What makes the simulation work

[`LibJoinF`][relation] retains [`LibJoinX`][join] and adds two tests.
The relation itself does not depend on the marking predicate `F`.

- **`loose`.** In a fitting whole of the merge before renaming, consider
  a run token at a key outside `priv` with no entry in the outside
  thread table. Stripping `priv` must leave **every part** admitted
  by that token's formula unchanged.
- **`tokApart`.** Neither pool may keep a token in a slot keyed by a
  running thread or a pending result of the other. The merge already
  separates the token maps from each other.

These clauses exclude [losing a private handle at a stop][obstruction]
and [changing the token collected with a result][guard]. Detach can
expose a formula whose syntax mentions a private key. If it admits
only empty parts, it still passes `loose`.

The [entry theorem][api] uses `W1`, machine equivariance, `NoInvent`,
persistence of actions and equivariance of the interpretation. Given
`G ⊆ D`, `Known E D ρ q` and `Fits sem ρ (E.part q)`, it constructs
the relation at `LibSt.start` with identity renaming and merge `ρ`.
The step, move and run headers also take locality, `TokNamed sem`
and `E.Named G`. Some cases use fewer laws.

| Source event | Conclusion at the merged pool |
| --- | --- |
| Either pool has a thread at bottom | `libJoinF_atBot` gives a thread at bottom from the relation alone. |
| Outside pool step | `libJoinF_step` gives one step. |
| [Inherited permission or result collection][outer] | The move of `E` has the **same mark**. |
| [Old thread acting outside or in its own table][inner] | One step. If the source move was marked, `F` holds at the **source** base state. |

The step and move theorems construct the target transition and a
related successor with a possibly different merge and renaming.
Krishnaswami uses [`TokRel`][runs] to trace newly exposed run tokens.
In the own-table case private names can grow. Token naming protects
old payloads at the fresh keys.

## Which runs transfer?

[`libJoinF_reach`][api] gives a finite target run to a related state.
[`Sys.Div`][sys] permits steps forever or steps to bottom.
`libJoinF_div` transfers that property without counting observer moves.

For arbitrary `F`, `libJoinF_live_inf` transfers infinity in the
[system that counts steps][live] **on both sides**. In the original
system `Inf` requires infinitely many marked moves. `libJoinF_inf`
uses `F := fun _ => False`, so a marked source move must remain a
marked target move. Inherited permissions can still be marked.

The [standard-heap client][return] runs a return from the ordinary
empty-wrapper start. Swapping the two pools gives a supplied related
state in which the old thread's return is a marked move. The still
base observer has **no moves** and the theorem supplies a step.
This one transition illustrates the distinction. It makes no claim
of an infinite run or of reaching the swapped state from that start.

## Relation to the independent guard

Silmaril's [comparison client][clients] proves `visible_iff` in both
directions without `TokNamed`. The [independent guard][guard] with
`Visible sem priv` is exactly `LibJoinF`. The merge fits, its product
is unique, and `apart_iff` identifies the two slot tests.
Under `TokNamed`, the independent guard with
`FreshOrEmpty sem (priv ∪ free)` implies this relation. Neither the source relation nor the author
theorems ask for literal formula freshness.

The client applies `libJoinF_move` to a marked inherited detach with
the singleton-emp interpretation. It gets a marked target move and
a related successor that **fails** literal freshness. This interpretation
differs from the standard one. The independent proofs using only
`ReflectsEmpty` cover outside steps and inherited moves. No full
simulation under that weaker guard is asserted here.

## Revised forward obligations

Compare the [preceding edition][forward] with the [new definitions][defs].
The [entry proof][entry] establishes `FwdStartOk` with all its premises.
The [next edition](krishnaswami-forward-s4.md) changes the test on
lock copies and retains the actual move label at the S4 stage.

- `FwdAt.heap` compares the products of the lock, thread-entry and
  environment slots selected by `slotTblEnv`. A heap joining the
  renamed real product also joins the lazy one.
- For a free lock copy outside `x.priv`, `dirty` now also allows a cell
  at a copied lock key or a token shared with the parked part. The
  stopped-thread test `dirtyTh` is unchanged.
- `FwdMoveOk` requires disjointness of the renamed label's given
  names from `x.env.free` for a rest-thread transition only when
  `TakesOut pre x` accepts that label. It tests the own table after
  applying `bdPerm pre`. Continuations count. Acquire and destroy
  count at absent locks or held copies outside `x.priv`. Join counts
  at an absent thread entry. Other labels fail the test.

Silmaril's [forward client][fwdclient] checks the held-copy boundary
and proves equivalence with the previous state relation when the
renamed real and lazy round tables are empty and there are no copied
locks. The theorem allows other slots to be occupied.

## Provenance and checks

The seven topics and their proofs come from Krishnaswami’s development.
In `notes/concurrent/refinement.md` §4.15, items 11–12
(lines 5641–5672), he credits an independent reading of the
forward conditions and model assistance on the soundness proofs. The
[scoped delta][delta] records the concurrent notes revision
`c16b8bf01ff6547512d0e49a678308e67fc9fd44` after
`c314fd3e43d75001809225c02af0b151f555c373`, then the Lean revision
`e4af7af9c2c80e8a1127c424e6398732ed3f78bd`. The latter adds five
soundness modules, revises two forward modules and extends the SC
import list. The [name table][names] maps 71 direct declarations
and 68 generated records. Seven direct forward declarations retain
their previous owners, including `RoundPool`, `Env.goOn` and `FwdHyp`.

Silmaril supplies the [module split][adapter], comparison and clients.
The author proof modules are independent of the clients and of
`GuardedLiberalJoin`. The [compiler check][audit] compares types,
data, recursor rules and five match auxiliaries. It normalizes moved
names, finite-set operations and kernel-equivalent eliminators.
For the 54 theorems it checks statements and hidden proof references.
Regeneration checks the adapted scripts. [Kernel replay][replay]
checks the proof terms without requiring identical tactic output.

From the Silmaril root, run the [public checks][check] in Bash.

```bash
bash tests/ssa/liberal-sound/check.sh
```

To repeat the original compiler comparison, supply a local Git store
with the three revisions and the prepared Lean 4.34.0 project at
`e4af7af9`. The [offline verifier][source] checks inputs and package
revisions. Without source arguments it checks the recorded export
and split files in Silmaril alone.

```bash
(cd "$SSA_LEAN" && lake --no-cache build +SSA.SC.Thread.PoolLiberalSound +SSA.SC.Thread.PoolLazyFwdStart)
python3 -B tests/ssa/liberal-sound/check_source.py "$SSA_SOURCE" --lean-dir "$SSA_LEAN"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[join]: krishnaswami-liberal-join.md
[relation]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSoundB/Defs.lean
[api]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSound/Thms.lean
[obstruction]: liberal-join-counterexample.md
[guard]: ../../../tests/ssa/guarded-liberal-join/README.md
[outer]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSoundC/Thms.lean
[inner]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSoundD/Thms.lean
[runs]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLiberalSoundA/Defs.lean
[sys]: ../../../Silmaril/SSA/Krishnaswami/Run/Sys/Defs.lean
[live]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Run/SysLive/Defs.lean
[return]: ../../../tests/ssa/liberal-sound/Return.lean
[clients]: ../../../tests/ssa/liberal-sound/Clients.lean
[fwdclient]: ../../../tests/ssa/liberal-sound/Forward.lean
[forward]: krishnaswami-unif-forward.md
[defs]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLazyFwd/Defs.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiLiberalSound/Thread/PoolLazyFwdStart/Thms.lean
[delta]: delta-liberal-sound.tsv
[names]: liberal-sound-names.tsv
[adapter]: ../../../tests/ssa/liberal-sound/sound.py
[audit]: ../../../tests/ssa/liberal-sound/Audit.lean
[replay]: ../../../tests/ssa/liberal-sound/Replay.lean
[check]: ../../../tests/ssa/liberal-sound/check.sh
[source]: ../../../tests/ssa/liberal-sound/check_source.py
