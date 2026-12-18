# Forward simulation with unmade names

[Neel Krishnaswami][credit] strengthens the state relation for forward
simulation twice in *ssa-v2*. The first revision excludes two historical
counterexample states. The second tracks where unmade names can occur
and revises the invariant for a run of rounds. Neither revision proves
the remaining environment cases or preservation of the stage invariant.

## Choosing a revision

| Source revision | Narrow headers under `Silmaril.SSA.KrishnaswamiForwardNames` | New names under |
| --- | --- | --- |
| [086d6bf5][a] | `Thread.PoolLazy…` | `SSA.V086d6bf5.SC.Pool` |
| [96c4f21a][b] | `StandIns.PoolLazy…` | `SSA.V96c4f21a.SC.Pool` |

Use `Defs` for definitions and `Thms` for proofs. Each revision has its
own aggregate. The [owner tables][owners] include the new
structures and generated families.
The two complete tables include unchanged names at their first
owners. For example, the later revision still uses the first revision's
`fwd_step_slotFree`. The `FwdAt` projections and obligations use the
relation of their own revision.

```lean
module

import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyFwdKey.Thms

#check SSA.V086d6bf5.SC.Pool.fwd_step_slotFree
#check SSA.V96c4f21a.SC.Pool.fwdk_tbl_of
#check SSA.V96c4f21a.SC.Pool.FwdAt.free_known
```

## What changed in the relation

Write `V = x.env.free` for unmade stand-ins of the liberal environment.
The independent [relation clients][relations] prove two equivalences
at an arbitrary fixed state with the same parameters on both sides.

* At 086d6bf5, `FwdAt` is the historical relation together with
  `keyFree`, `slotFree` and `privTk`. The round's thread, result, lock
  and thread-table keys, the rest's thread and result keys, and `x.priv`
  avoid `V`. Every part in a round slot avoids tokens at `V`. The
  liberal environment's part has no token at `x.priv`.
* At 96c4f21a, add `V ⊆ x.seen`, disjointness of `V` and `x.wait`,
  and disjointness of `gh.Pc` and `V` **when the real rest pool is
  nonempty**. These are `freeSeen`, `freeWait` and `pcFreeL`.
  Initial states require key and slot exclusion at both pins.
  The second also requires `o.free ⊆ sn`.

The [witness clients][witnesses] use the two independent Lean
refutations for the historical relation at f0941925.

| Historical obligation | Witness and violated premise in both new relations |
| --- | --- |
| `FwdEnvOldMakeOk` | In the formalization of Krishnaswami's fork, 1 is both a round thread key and an unmade name. This violates `keyFree`. Clearing the free set gives a related start in both revisions. |
| `FeeAfterNodeOk` | In the independent stopped-thread join, the observer has a token at a private entry. This violates `privTk`. Krishnaswami's particular lock-release scenario remains a manuscript argument. |

Both historical negations concern specific models. Neither is a
negation at the revised premises. The clients prove no reachability,
minimality or general sufficiency of the added premises.

## Which historical premise fails

At [f0941925](krishnaswami-fwd-env-rest.md), the independent
`OldMake.oldMake_false` and `AfterNode.afterNode_false` negate
`FwdEnvOldMakeOk` and `FeeAfterNodeOk` for their respective concrete
models. Krishnaswami supplied the original fork example and the
private-token objection. The join is an independent variant.

All times below are Krishnaswami's author timestamps on
17 December 2026, in UTC.

| Revision | Time | Fixed-state check |
| --- | --- | --- |
| f0941925 | 20:19:20 | Both historical states satisfy `FwdAt`. |
| 086d6bf5 | 20:42:33 | The fork fails `keyFree`. The join fails `privTk`. |
| 96c4f21a | 20:47:20 | The same two failures. |

[Witnesses.lean][witnesses] excludes the two states at 086d6bf5 and
96c4f21a. At 96c4f21a it also proves that the five other added fields
hold at each state. Together with the [relation equivalences][relations],
this isolates the failing field in each revision.

### Later checks outside this release

The library and `Witnesses.lean` end at 96c4f21a. On 17 December 2026,
a separate independent Lean check outside this release used the
`FwdAt` fields from two later revisions by Krishnaswami.

| Revision | Author time (UTC) | Change from 96c4f21a in `PoolLazyFwd` |
| --- | --- | --- |
| `13afee2b9ea47c395b04dd782f6372515c7e0a50` | 21:19:36 | Identical file. |
| `3d458426bf8193e9c250397f91c85c21fafa2091` | 21:35:42 | Adds `slotPriv`, `privLk`, `privTh` and `cpHeld`. |

The 214 imported Lean files have the same Git blob IDs at all three
pins. At each later pin the separate check proved that the full
relation excludes both historical states. At the fork it constructed
every field except `keyFree`. At the join it constructed every field
except `privTk`. These results concern only the two fixed states.
They establish neither reachability nor the necessity or sufficiency
of any clause for forward simulation.

## Proofs and remaining cases

The following status applies to 086d6bf5 and 96c4f21a.

Krishnaswami proves `fwdStartOk`, `fwdStepOk` for the round and
`fwdMoveContOk` for taking its result, subject to the stated
hypotheses. For a move by a thread of the rest he proves the base
and fork cases. Seven further cases remain in the reduction to
`FwdMoveThrOk` — newlock, stop, join, detach, acquire, release and
destroy. The distinction between a round step and a move by a
thread of the rest matters here.

For environment moves, `fee_start` handles the start phase,
`fee_after_keep` handles a quiet move keeping the product after the
result, and `feo_start` handles an old thread at the start with
unchanged free set. The two reductions have the following premises.

| Theorem | Required cases |
| --- | --- |
| `fwdEnvERestOk` | `FeeAfterQuietOk` and `FeeAfterNodeOk` |
| `fwdEnvOldOk` | `FwdEnvOldMakeOk` and `FwdEnvOldAfterOk` |

The [first][cases-a] and [second][cases-b] clients apply the
reductions and check that missing or interchanged premises fail.
Before these revisions, the notes described two of the cases as
false. Some upstream declaration comments retain that description.
The versioned headers distinguish the earlier objection from the
open obligation.

## Stages and runs

At 086d6bf5 the head still requires exact equality.
Krishnaswami's notes object to the return step at cf4d4394. An exact
reading has no result under `NoRes`, whereas a return puts a result
in the outbox. This is a manuscript objection to the old `S4KeepOk`.
There is no Lean refutation of that proposition here.

At 96c4f21a the following changes matter.

* `S4At.head` permits equality with the first reading **or** one real
  system step after it, with a nonempty outbox and empty list tail.
  The independent [stage clients][stage] derive equality when a later
  round exists. The disjunct does not require a particular step label.
* `sdG` requires `sd ⊆ G` and the initial known set of `Rounds` is
  `G`. `OLOk.fixD` and `startD` preserve the initial round names
  under the opaque renaming and include them in the real known set.
  The stage client proves that `NotGiven` is the old condition together
  with membership in the round's initial known set.
* `NoExp` excludes tokens at free lock copies outside `x.priv` after
  **any** `RawChain` from a product of the selected slots. It has no
  thread-copy clause at this pin. `thPriv` and `thPrivR`
  require the rest's thread-table keys to be private in the stage and
  in every opaque reading. For a free lock copy outside the private
  set, `i6` and `i6k` require a corresponding key in a later round's
  `PL`. These existential clauses do not identify a unique last writer.
* Both `S4KeepOk` and `FwdRunOk` additionally require, for **all**
  `D, z, p`, that `G ⊆ D` and `(z, p) ∈ sumPost Set.univ (J D)`
  imply `Jr z p`. The caller still owes that implication.

```lean
module

import Silmaril.SSA.KrishnaswamiForwardNames.Thms

#check SSA.V086d6bf5.SC.Pool.fwdRunOk_of
#check SSA.V96c4f21a.SC.Pool.S4At.i6k
#check SSA.V96c4f21a.SC.Pool.fwdRunOk_of
```

At each pin `fwdRunOk_of` derives `FwdRunOk` from `S4KeepOk`.
The run obligation itself still quantifies over the forward hypotheses,
`PEHyp`, `GivenChainOk`, round step and move obligations for varying
environments, `UnifHypR` and the loop-body comparison. It asks for a relation with initial states,
a matching step under the safety and outbox premises, and a matching
move with the same mark followed by finitely many silent moves under
the result and rest-pool premises. These modules
do not establish `S4KeepOk`, unconditional `FwdRunOk` or `Unif`.

## Checking the three revisions

Run these commands from the Silmaril root with the pinned dependencies
already built. The [test target][test] rebuilds the topic in temporary
directories, treats warnings as errors and checks the guide examples.
It loads the heap, stage and three forward editions in both orders.
It checks the declared first owners, the private proof dependencies
and their axioms, then replays both joint imports with a fresh kernel.

```sh
lake --wfail build +Silmaril.SSA.KrishnaswamiForwardNames.Thms \
  +Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms \
  +Silmaril.SSA.KrishnaswamiStageInvariant.Thms \
  +Silmaril.SSA.KrishnaswamiForwardHeap.Thms
lake env make -f tests/ssa/forward-names/Makefile check
```

For the [source check][source], set `SSA_SOURCE` to a local Git store
with Krishnaswami's pinned objects. The checker fetches nothing. It
verifies every Lean path and digest in the three deltas, inventories
the named declarations, checks that reused declarations have unchanged
source, and compares the new public signatures, definitions and proof
scripts after explicit adaptations.

```sh
make -f tests/ssa/forward-names/Makefile source SSA_SOURCE="$SSA_SOURCE"
```

The table column `edition` marks earlier owners with `F`, the first
revision with `A` and the second with `B`. The `header` column gives
the import for each name. The first and second tables cover the
`PoolLazyFwd*`, `PoolLazyS4`, `PoolLazyS4Frame` and `PoolLazyS4Inv`
declarations. The historical table covers the eleven new modules only.

The main adjustments to Krishnaswami's scripts are field qualifications,
explicit parameters on hidden theorems and the nightly names of the two
conditional rewrite rules. In `PoolLazyFwdEnvLem` the proof unfolds
`cfg0` and uses a single inverse-action rewrite. In
`PoolLazyFwdEnvERestC` and `PoolLazyFwdKey` it unfolds the label
functions before simplification. In `PoolLazyFwdContStart` a local
equality by reflexivity computes the given names. These changes avoid
generating conflicting equations for earlier owners.
The [proof check][proofs] compares all 169 forwarded author proofs
and their auxiliary declarations with a second elaboration of the
adapted scripts without forwarders. It compares theorem bodies in
that common import environment. It does not require proof terms from
different compilers or different imported lemmas to be identical.

### Comparing to the original compiler

Build the original modules separately at each pin with Krishnaswami's
Lean 4.34.0 and matching dependencies. In the Bash example below,
`ORIGINAL` holds prepared, unmodified source checkouts named after the
three short pins. `SNAPSHOTS` is an absolute scratch path. Run from the
Silmaril root. The [exporter][snapshot] works with either compiler.
It compares the universe parameters, binder annotations, types,
definition values, inductive layouts and recursor rules. It uses the
source names of constants and projection owners and ignores metadata
and macro scope numbers. For `FwdAt`, `OLOk` and `S4At` it checks the
generated `recOn` and `casesOn` shapes. Lean 4.34 uses the recursor
with a possible eta expansion of the minor premise. The nightly
applies that premise to every field in order and defines `recOn` by
`casesOn`. The exporter translates the checked recursor form to the
latter form for these six helpers per successor revision. The theorem
bodies are checked separately as described above.

The two compilers also elaborate finite-set union differently. The
exporter kernel-checks the active operation at an arbitrary element
type, equality decision procedure and two operands. It requires
definitional equality with the finite set built from
`Multiset.ndunion s.val t.val` and its duplicate-freeness proof.

Only a fully applied `Union.union` with `Finset.instUnion` on 4.34.0
corresponds to `Max.max` with `Finset.instMax` on the nightly. The
exporter checks the universe, the exact `Finset` type, both occurrences
of the element binder and its adjacent decision binder. It rechecks
each affected expression in the native kernel, preserves the operands
in order and counts nested applications individually. Controls reject
other containers, similar names, stray instances, wrong binders or
universes, partial and extra applications, and intersection.

| Revision | Records | Records containing union | Union applications | Raw 4.34.0 SHA-256 |
| --- | ---: | ---: | ---: | --- |
| f0941925 | 38 | 23 | 82 | `d8f3000f9fa8a9a0f19d724d80e2de7da4cae8a15375c81c6edad75a11d72d92` |
| 086d6bf5 | 290 | 71 | 344 | `8a57fd706660c06888c590e6175d57c6f170e9d7a201156299504e1df47558a6` |
| 96c4f21a | 301 | 72 | 351 | `061a4eb64d5ea1aae2ce7621b31662f4a016b67e47dc167c4da024dd91f0ba69` |

The raw stream on standard output retains the compiler's union
spelling after the name and eliminator conversions above.
`--paired` writes the same records using the other spelling.
The [checker][fingerprints] pins both raw SHA-256 digests for every
revision. The default test checks the nightly export and its paired
stream against these fingerprints. To compare fresh original builds,
the commands below produce **both files per pin**. Each raw file must
match the other compiler's paired file byte for byte.

```bash
set -eu
t="$PWD/tests/ssa/forward-names"
mkdir -p "$SNAPSHOTS"
for rev in f0941925ff744392f35ff862be1fee22e9cd6ad8 \
           086d6bf5475828856f8feeec52f913435c46d3e7 \
           96c4f21acce798cf04d904aef15fc5d696b0917c; do
  pin=${rev:0:8}
  tables=("$t/owners/$pin.tsv")
  if [[ $pin != f0941925 ]]; then tables+=("$t/$pin.tsv"); fi
  (
    cd "$ORIGINAL/$pin/lean"
    test "$(git rev-parse HEAD)" = "$rev"
    git diff --exit-code HEAD -- .
    lake env lean --version | grep -F 'version 4.34.0,'
    mapfile -t mods < <(awk -F '\t' 'FNR>1 {print "+SSA.SC.Thread."$1}' "${tables[@]}" | sort -u)
    lake build "${mods[@]}"
    lake env lean -DwarningAsError=true --run "$t/Snapshot.lean" \
      --paired "$SNAPSHOTS/$pin.paired.txt" source "${tables[@]}" > "$SNAPSHOTS/$pin.txt"
  )
done
SNAPSHOTS="$SNAPSHOTS" lake env make -f "$t/Makefile" check
```

The direct comparisons cover 38, 290 and 301 distinct names respectively.
An export from sources compiled with Silmaril's nightly checks that
compiler only. It cannot stand in for the original 4.34.0 build.

[fingerprints]: ../../../tests/ssa/forward-names/check.py
[test]: ../../../tests/ssa/forward-names/Makefile
[source]: ../../../tests/ssa/forward-names/check_source.py
[proofs]: ../../../tests/ssa/forward-names/Proofs.lean
[snapshot]: ../../../tests/ssa/forward-names/Snapshot.lean

## Source and attribution

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolLazyFwd*`,
`PoolLazyS4` and `PoolLazyS4Inv`, revisions
`086d6bf5475828856f8feeec52f913435c46d3e7` and
`96c4f21acce798cf04d904aef15fc5d696b0917c`.
The two copies of `notes/concurrent/refinement.md`, §4.15, items
11–12, lines 5944–6025, have SHA-256
`9136a180b9f4efbbcdbe4e8dacddaae9ff04d758bd9b3042ec5492c7b3ed003c`.
The statements and supporting proofs in the versioned library are
Krishnaswami's. The state comparisons, controls, guide and checks are
independent additions.

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[owners]: ../../../tests/ssa/forward-names/owners/
[a]: ../../../tests/ssa/forward-names/086d6bf5.tsv
[b]: ../../../tests/ssa/forward-names/96c4f21a.tsv
[relations]: ../../../tests/ssa/forward-names/Relations.lean
[witnesses]: ../../../tests/ssa/forward-names/Witnesses.lean
[cases-a]: ../../../tests/ssa/forward-names/Thread.lean
[cases-b]: ../../../tests/ssa/forward-names/StandIns.lean
[stage]: ../../../tests/ssa/forward-names/Stage.lean
