# SC forward entry, finite runs and tight moves

[Neel Krishnaswami][notice] proves **entry** for his revised forward
simulation (S3). Silmaril derives the original entry obligation from
that theorem. The two relations still differ, even on the standard
heap. The forward step and move obligations and both partial
equivariance obligations are **statements only** at this revision.
Krishnaswami [subsequently refuted `PEOk`](#partial-equivariance).

Krishnaswami also proves preservation of prefix conditions with a heap
guard, finite backward simulation (S6), and simulations for an observer
that reports only the names each move makes.

See the [next forward revision and liberal observer soundness](krishnaswami-liberal-sound.md).

This edition of *ssa-v2* ends at
`c314fd3e43d75001809225c02af0b151f555c373`. The source is
`lean/SSA/SC/Thread/` and `notes/concurrent/refinement.md` §4.15,
“the sixteenth pass”, lines 5483–5632. Krishnaswami credits model
assistance with the proofs and identification of the missing heap
premise. The [entry comparison][comparison], [clients][clients],
[comparison at arbitrary states][history],
[standard-heap example][example] and [tight-observer comparison][tight-client]
are independent Silmaril work.

```lean
module
import Silmaril.SSA.KrishnaswamiUnifForward.Thms

open SSA.Vc314fd3e.SC.Pool

#check fwdStartOk
#check Comparison.originalStart
#check PreStart.step_of_free
#check PreOut.move
#check back_reach_gh
#check tight_live_inf
#check SSA.Vc314fd3e.Sys.Sim.live

-- These names denote propositions to prove.
#check FwdStepOk
#check FwdMoveOk
#check PEOk
#check GivenTakenOk
#check SSA.V9a240ab8.SC.Pool.FwdMoveOk
```

## Which statement belongs to which revision?

The [digest table][delta] records the nine affected paths at each
revision in parent order. A dash means the path is absent.
The [original][old-names] and [corrected][names] name tables give
the full source and importable names, including generated declarations.

| Revision | Change in the SC modules or refinement note |
| --- | --- |
| [`710257e1`][counting] | Counting simulation. The note proposes finite backward reach and tight moves. |
| `a8b3b257` | First sixteenth-pass statement in the note. |
| `9a240ab8` | First `PoolLazyFwd` and `PoolSidesPE` statements. |
| `52ef7822` | The note records corrections to the forward relation and move premise. |
| `c5ae4fbf` | Revised `PoolLazyFwd`, entry proof in `PoolLazyFwdStart`, and `PoolTight`. |
| `5da8f37b` | Finite simulation in `PoolLazyBackReach`. |
| `881d8dc1` | The note explains the prefix heap premise and finite simulation. |
| `c314fd3e` | Guarded prefix proofs in `PoolLazyPreKeep`. |

Use `Silmaril.SSA.KrishnaswamiUnifForward` followed by the suffix below.
Each narrow import of the forward relation excludes the other relation.
The [umbrella][api] imports both. The counting interface still owns
`PreStart`, `BackStart` and `LzBackT`.

| Import suffix | API |
| --- | --- |
| [`.Historical.PoolLazyFwd.Thms`][old] | `SSA.V9a240ab8.SC.Pool.FwdAt` and the original three obligations |
| [`.Thread.PoolLazyFwd.Thms`][fwd] | Corrected relation and obligations in `SSA.Vc314fd3e.SC.Pool` |
| [`.Thread.PoolLazyFwdStart.Thms`][entry] | Corrected entry proof |
| [`.Comparison.Thms`][comparison] | Independent proof of the original `FwdStartOk` |
| [`.Thread.PoolLazyPreKeep.Thms`][prefix] | Prefix preservation and `PreOut` |
| [`.Thread.PoolSidesPE.Thms`][pe] | Systems with sides and the two obligations, unchanged since `9a240ab8` |
| [`.Thread.PoolLazyBackReach.Thms`][back] | Finite simulation in the backward direction |
| [`.Thread.PoolTight.Thms`][tight] | Tight observer, forward and reverse simulations, and live lifting |

## Forward simulation

`FwdAt` relates a real round beside `Env.goOn` to a lazy round at
an ordinary state. It tracks a renaming `θ`, a list of future
bindings `pre` and a ghost `gh`. The [shared header][shared] owns
`RoundPool`, `Env.goOn`, its action, `CopyKept` and `FwdHyp` for
both readings. The relation and its dependent obligations differ.

| Clause | First reading at `9a240ab8` | Corrected reading from `c5ae4fbf` |
| --- | --- | --- |
| `FwdAt.heap` | A frame joins the lazy product renamed by `bdPerm pre`. | It joins the real displayed heap renamed by `θ`. In both versions the conclusion is that it can join the lazy displayed heap. |
| `FwdAt.phase` | Use `PreStart` or `BackInvAt` with the actual liberal free set. | Read the invariant with that set erased by `noFree`. Separate `libFree`, `tkFree` and `gFree` clauses still protect old threads and the base state, tokens and permanent names. |
| `FwdStartOk` | Require the original `PreStart`. | Require `PreStart` at `LibSt.noFree o`, knowledge at the actual lazy state and the three free-name exclusions. |
| `FwdStepOk` | Uses the first relation. | Its text is unchanged, but its premise and conclusion use the corrected relation. |
| `FwdMoveOk` | No free-name test on what a rest thread receives. | For every witnessing `RsThr` label, its given names mapped by `θ` must avoid `x.env.free`. |

The earlier phase imposes confinement on the round pool that the
revised phase relaxes. The added move premise restricts the transitions
for which simulation is demanded. Since the heap test and relation
also change, a proof of one whole obligation cannot simply be used at
the other type. [`agreeAt`][history] proves equivalence of the
**state relations** when the liberal free set is empty and the two
renamed heaps agree. It makes no assumption that either condition
persists. There is no theorem here identifying the two move obligations.

`fwdStartOk` proves the corrected `FwdStartOk` at the identity
renaming, empty list and empty ghost. Both pools must agree on their
table and satisfy `RoundPool` under the result map. Entry also needs
the prefix, support, fit and knowledge premises in the definition.

Silmaril's [`Comparison.originalStart`][comparison] proves
`SSA.V9a240ab8.SC.Pool.FwdStartOk` with its exact original premises.
Erasing the free set preserves the supports needed by `PreStart`.
The original prefix supplies the other exclusions and knowledge at
the actual state. Apply `fwdStartOk`, restore the original prefix
clause and use the identity renaming on both heaps. This proof works
even for a nonempty free set.

The [standard example][example] applies both theorems to a returning
thread with ID 3. Setting the liberal free set to `{3}` instead gives
`differentPhases`. The revised relation holds. Both alternatives of
the historical phase would need a support of the round pool avoiding
3, but every support contains each running ID. This separates the
relations on states. It leaves open which such states arise from
a previous stage.

## The prefix before continuation

`PreStart.step_of_free` requires W1, `NoInvent`, `PreStart` and
`Disjoint (supp g.1) o.free`. Token separation alone leaves a
possible name in the displayed heap. The note describes how a read
could bring it into a thread and invalidate confinement. This is
Krishnaswami's argument in prose.

A move between two prefix states preserves `PreStart` under W1,
`NoInvent`, persistent actions and a named base observer. At its
endpoint `PreStart.move_part` identifies the display as
`stripTok o'.priv o'.prod`. Then `PreStart.free_of_part` gives the
heap premise for a subsequent step. The client `moveThenStep`
composes these results and preserves `PreOut` as well.

`PreOut σ o` says that running IDs in `σ` are disjoint from IDs
in the old pool's outbox. `prefixReturn` preserves this property
and `PreStart` while a real return fills the **current** outbox.
The initial displayed-heap premise remains an obligation of the stage.

## Partial equivariance

`sdSys` tracks which lock and thread entries belong to the pool.
`sdCut` additionally requires `StepFix` or `MoveFix` when a part
crosses sides. Removing an output requires the permutation to fix
its ID, value, part and run-token entry. `cutRejectsCollection`
exhibits the exclusion when the value changes.

`PEOk` asks for a mixed table and a run beside a renamed script
under a swap with a fresh name. The same label must remain possible
for every fitting final move taking from the pool side.
`GivenTakenOk` asks, under refinement and support hypotheses, for
a path to the same endpoint with a pool step changing an observer-side
entry whose old part names the disclosed atom. The proposition does
not identify that path with any prescribed transition sequence.
Neither proposition is an axiom or a theorem here. Full (S3), (PE),
the divergence stage and `Unif` remain outside these results.

**Later result, 17 December 2026.** [Krishnaswami][notice] proves
[`peOk_false`](krishnaswami-pe-known.md) under `PEHyp` in `lean/SSA/SC/Thread/PoolSidesPEFalse.lean`
at `eacde6ef2bf24484bb990e54ee63f9546111c73c` (SHA-256
`8f1ab60b6970e4ca5a86877efa775d224833a9f41d68eabb2d7752cda976e128`).
`PoolSidesPE.lean` is byte-identical at the two pins. The swapped
history can require a move to make a name already reserved at the
renamed start. In `PoolSidesPEGiven.lean`, his `givenTakenOk_of`
uses a different premise, `PEOkKn`. The refutation concerns `PEOk`
and does not settle `GivenTakenOk` or `Unif`. This import stops at
`c314fd3e` and contains neither later proof.

## Two finite proofs

Krishnaswami's `back_reach_gh` inducts from the **first** transition.
It assumes `BackHyp`, initial knowledge and invariant, and
empty outboxes, safe actions and matching displayed tokens at **all
reachable states**. For any initial ghost and a fixed list admissible
at the endpoint, that list is admissible initially. Every related
target reaches a related endpoint with some ghost. `back_reach`
specializes the initial ghost to empty. Neither theorem requires the
marking to hold or a bottom thread.

The independent [`LazyReach.simulate`][finite] inducts from the
**last** transition, on one path. It needs empty outboxes along
that path, safety before each transition and display agreement only
at the endpoint. One final ghost and invariant work for all endpoint
lists and related targets. The independent `LazyReach.back_reach`
chooses the endpoint's bindings and proves bottom in the inner pool.
The [clients][clients] recover the exact type of the author's
`back_reach_gh` from `simulate` and separately apply his
`back_reach` with his entry construction at a supplied list.
Neither proof is substituted for the other.

## Two tight-observer simulations

Krishnaswami's `Env.tight E` and the independent
[`E.tightened`][independent] agree definitionally. Moves retain
their labels and marks and report the made set as the learnt set.
The forward `tight_sim` uses `E.Named G`. The independent
`Tight.project` needs only the inclusion of made names in learnt names.

In reverse, both proofs rename fresh names while fixing the initial
reservation. `TightRel` asks for knowledge on the tight side and
equality of the renamed pool and observer. The independent relation
also requires the renamed reservation to fit inside the original one.
[`forgetReservation` and `smallerReservation`][tight-client]
prove the implication and separate the relations on arbitrary states.
The separation makes no reachability claim.

Krishnaswami's `tight_inf` and `tight_live_inf` transfer runs back
from the same known start under W1 and equivariance of the machine
and formula semantics. `tight_div` uses equality of the autonomous
steps and bottom test. `liveBothWays` combines his general
`Sys.Sim.live` and reverse transfer with the independent projection
to prove equivalence when pool steps also count.

## Reproduce

The [compiler audit][audit] checks 113 declarations at the final pin
(42 explicit and 71 generated). Of 86 at the first Lean pin, 60 keep
the same owners. The other 26 belong to the historical scope, including
the constructor, recursor, 17 projections and three helpers of the
first relation. The audit also checks three `TakesPool` auxiliaries
at both pins and three `tightMulAction` auxiliaries at the final pin.
The source inventory excludes private names and proof-only
simplification and equation lemmas generated during elaboration.

The comparison covers universe parameters, types, data values and
recursor rules. It aligns finite-set instances and checks structure
eliminators against a common recursor application in each kernel.
For theorems it compares statements and checks all 18 public proof
references. [Regeneration][adapter] compares the adapted scripts,
including 22 private proofs. The [replay][replay] checks the owner
and hidden proof of the independent entry comparison separately.
It checks the type and universes of `fromOnePath` against
`back_reach_gh`, audits transitive dependencies and replays them in
an empty kernel in both import orders. It requires a unique owner
for every declaration in the two new namespaces. The only repeats
allowed are identical equation and congruence lemmas generated for
earlier dependencies.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiUnifForward.Thms
t=tests/ssa/unif-forward
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/{unif-counting,lazy-reach}/{Clients,Examples}.lean
         tests/ssa/pool-tight/Replay.lean "$t"/{Clients,History,Examples,Tight}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 -B "$t/check_source.py"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 7 KrishnaswamiUnifForward
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for f in "${clients[@]}"; do
    mkdir -p "$tmp/$(dirname "$f")"
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/${f%.lean}.olean" "$f"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Replay.lean"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

By default the [source checker][checker] compares the Silmaril
exports with fingerprints of the source compiler's output. For
direct comparison, supply a local Git store containing the interval
and two Lean 4.34.0 projects with their pinned dependencies.
`SSA_FIRST` and `SSA_FINAL` are the Lean project directories at
`9a240ab84a27c688ac6b175dea8a19424b47008c` and
`c314fd3e43d75001809225c02af0b151f555c373` respectively.

```bash
(cd "$SSA_FIRST" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwd +SSA.SC.Thread.PoolSidesPE)
(cd "$SSA_FINAL" && lake --no-cache build +SSA.SC.Thread.PoolLazyPreKeep \
  +SSA.SC.Thread.PoolLazyFwdStart +SSA.SC.Thread.PoolSidesPE \
  +SSA.SC.Thread.PoolTight +SSA.SC.Thread.PoolLazyBackReach)
python3 -B tests/ssa/unif-forward/check_source.py "$SSA_SOURCE" \
  --first-dir "$SSA_FIRST" --lean-dir "$SSA_FINAL"
```

The checker verifies the parents and hashes, 220 and 228 source build
inputs respectively, and the pinned compiler and dependency revisions.
Add `--output NEW_DIRECTORY` to save the 17 regenerated modules and
the two name tables. The original projects emit linter warnings.
Silmaril preserves unused public parameters explicitly and builds
with warnings treated as errors.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[counting]: krishnaswami-unif-counting.md
[delta]: delta-unif-forward.tsv
[names]: unif-forward-names.tsv
[old-names]: unif-forward-9a240ab8-names.tsv
[api]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thms.lean
[old]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Historical/PoolLazyFwd/Defs.lean
[fwd]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolLazyFwd/Defs.lean
[shared]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolLazyFwd/Shared/Defs.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolLazyFwdStart/Thms.lean
[comparison]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Comparison/Thms.lean
[prefix]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolLazyPreKeep/Thms.lean
[pe]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolSidesPE/Defs.lean
[back]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolLazyBackReach/Thms.lean
[tight]: ../../../Silmaril/SSA/KrishnaswamiUnifForward/Thread/PoolTight/Thms.lean
[finite]: lazy-reach.md
[independent]: ../../../Silmaril/SSA/PoolTight/README.md
[clients]: ../../../tests/ssa/unif-forward/Clients.lean
[history]: ../../../tests/ssa/unif-forward/History.lean
[example]: ../../../tests/ssa/unif-forward/Examples.lean
[tight-client]: ../../../tests/ssa/unif-forward/Tight.lean
[audit]: ../../../tests/ssa/unif-forward/Audit.lean
[adapter]: ../../../tests/ssa/unif-forward/forward.py
[checker]: ../../../tests/ssa/unif-forward/check_source.py
[replay]: ../../../tests/ssa/unif-forward/Replay.lean
