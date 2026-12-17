# Which move must the lazy observer match?

In [Neel Krishnaswami’s][notice] SC forward simulation, two labels can
lead to the **same observer state**. Only one may agree with the result
in the pool’s outbox. His revised `FwdMoveOk` tests the label of the
actual move. [Silmaril’s standard-heap example][labels] exhibits the
difference and constructs the fitting system move.

Krishnaswami proves **entry** and that **three cases imply the
revised move obligation**. The cases themselves, the pool step,
`GivenChainOk` and the full stage obligation `FwdRunOk` are
propositions at these pins. This is an edition of his seventeenth
pass in *ssa-v2*, `notes/concurrent/refinement.md` §4.15 and
`lean/SSA/SC/Thread/`. His two Lean commits credit model assistance.
See also the [later changes](#later-changes).

```lean
module
import Silmaril.SSA.KrishnaswamiForwardS4.Thms

open SSA.V79f482db.SC.Pool

#check fwdStartOk
#check Comparison.earlierState
#check Comparison.fewerCopies
#check GivenChainOk
#check FwdRunOk
#check SSA.V85664de6.SC.Pool.FwdRunOk
#check SSA.V85664de6.SC.Pool.fwdMoveOk_of
```

## Choose a revision

The [manifest][delta] gives SHA-256 digests for the eight affected
paths at each of six successive revisions. The two name tables include
the shared declarations and generated constructors, fields and
eliminators of the three source modules.

| Pin | What changed |
| --- | --- |
| `eacde6ef` | Baseline. The forward pair is unchanged from [`e4af7af9`][table]. |
| `51c2e261` | Seventeenth-pass design in the concurrent notes. |
| [`79f482db`][first] | Revised `PoolLazyFwd` and `PoolLazyFwdStart`. New `PoolLazyS4` with the stage and chain statements. |
| `6f4bc0ab` | Status and qualifications in the refinement note, including the path issue for prior receipt. |
| `b4b5a438` | The note identifies the lost label at line 5704. |
| [`85664de6`][second] | `PoolLazyFwd` separates the witness of the system move and proves the case split. |

Use the [umbrella][api] or append one of these suffixes to
`Silmaril.SSA.KrishnaswamiForwardS4`.

| Narrow import suffix | Main declarations |
| --- | --- |
| [`.Thread.PoolLazyFwdStart.Thms`][entry] | `SSA.V79f482db.SC.Pool.fwdStartOk` |
| [`.Thread.PoolLazyS4.Thms`][stage] | `FwdMoveOk` and `FwdRunOk` in `SSA.V79f482db.SC.Pool` |
| [`.Labelled.PoolLazyS4.Thms`][newstage] | `FwdMoveOk`, `fwdMoveOk_of` and `FwdRunOk` in `SSA.V85664de6.SC.Pool` |
| [`.Comparison.Thms`][comparison] | Independent Silmaril comparisons in `SSA.V79f482db.SC.Pool.Comparison` |

The two stage imports exclude each other’s move and run obligations.
**The source of `PoolLazyS4` is identical at both Lean pins**, but its
quantified move premise resolves to a different proposition. The
[replay][replay] checks both dependencies. The common relation, entry,
step, chain and stage hypotheses keep their first owners.

## The relation and its entry

Compared with the [table and environment products][table],
the [new relation][state] adds `names`. Every known real name must
have a known lazy image. Its `dirty` clause permits a deferred
release when the label mentions an outstanding name, the part
contains a cell of a free private lock copy, or it overlaps a
parked token. A held copy alone no longer suffices. The new
`CopyKept` likewise protects only the free lock copies, and still
protects private thread copies. The table-inclusive heap clause
uses the existing `slotTblEnv`.

Silmaril’s `Comparison.earlierState` forgets `names` and uses the
free copy as a witness of the earlier overlap condition.
`Comparison.fewerCopies` goes the other way on the guard.
The [entry client][clients] recovers the earlier entry theorem from
the new one. These implications on states and guards do not identify
the transition obligations.

## The move witness

At `79f482db` the system move hides its label. Copy preservation is
required if **no** rest-thread label connects the observer endpoints.
The disclosure guard ranges over **every** such label, after
`TakesOut` and translation of its result by `τz` using `LRel`.

At `85664de6` the [move statement][moves] takes a reservation,
two pools and observer states, the made and learnt sets, label, fitting
world and mark. A matching base observer move needs `CopyKept`.
A matching rest-thread move needs the disclosure guard for every
corresponding lazy label of **this** real label. Other premises still
cover good results, no rest output afterwards and, outside the
prefix, no round output afterwards.

`fwdMoveOk_of` combines `FwdMoveEnvOk`, `FwdMoveThrOk` and
`FwdMoveContOk`. The common conclusion `FwdMoveTo` asks for a lazy
move with the same mark followed by zero or more unmarked moves.
The new renaming agrees on all previously known real names. A pool
step also requires this agreement and keeps the observer state fixed.

In [`twoLabels`][labels], resuming with the number 7 or the name 3
gives the same rest thread. Only the second label discloses 3, a name
in the liberal free set. `actualCollection` proves a fitting unmarked
system move and rejects collection of the name from the numeric
outbox. `selectedLabel` checks the guard with identity renaming and
result map. This separates the premises. It establishes neither a
counterexample to forward simulation nor reachability from a stage.

## Chains and stages

The [chain definitions][chain] distinguish two tests. `IsTake` permits
acquire, destroy and join. `TakesPool` tests a particular side of
the table and also permits a continuation. `TakeChain` allows zero
or more fitting takes, retaining on the pool side only unchanged
entries. `sdDark` constrains pool steps at observer-side entries
for one name and leaves observer moves unchanged.

Under `PEHyp`, refinement, start, fit and support hypotheses,
`GivenChainOk` excludes a known name outside the comparison support
from the last label. It requires a run of `sdDark`, then a
`TakeChain`, then a fitting move taking from the pool side.
The earlier [`GivenTakenOk`][pe] asks for **some** path through
a receipt to the same endpoint. It cannot by itself identify the
steps taken on a specified path.

`Env.roundEnv` tightens the observer beside the liberal environment.
`StageOk` starts with one thread in the loop invariant and includes a
support for the comparison pool disjoint from the liberal free set.
`FwdRunOk` asks for a relation contained in `FwdAt`, closed under
guarded steps and moves and containing the prescribed entries. It
assumes `FwdHyp`, `PEHyp`, `GivenChainOk`, `UnifHypR`, the body
refinement, and a family of both one-transition laws over all
indicated observers and parameters. Copy preservation and the
disclosure test need to be discharged inside the run argument.
There is no proof of the stage or of full `Unif` here.

## Later changes

On 17 December 2026 Krishnaswami supplied
[`givenChainOk_of`](krishnaswami-forward-chain.md) under
`PEOkKn` in `lean/SSA/SC/Thread/PoolLazyS4Chain.lean` at
`12a1dcfa25edb35efda91b7370db4d45d2fa11b1`. At
`e0e5f17e43374716da33145316c1971267c7fd24` his `PoolLazyFwd.lean`
asks for a support whose images are known, adds an empty real rest
outbox, and requires agreement only on names with known images.
At `c44d1a9d3a0624998e63e1219a4112ad1ee31bd5` the phase uses the
real rest pool and the heap test can omit slots with equal parts.
At `15c66f83` he proves the [ten round-step cases](krishnaswami-forward-step.md)
for the free-copy observer and splits the two remaining kinds of move.
Those revisions are outside this import.

## Reproduce

The [audit][audit] and [shared exporter][exporter] compare 89 and 94 public declarations respectively,
eight compiler auxiliaries, the entry proof reference and the later
case-split proof reference. They compare universe parameters, types,
data values and recursor rules, including the indexed chain and its
generated `below` family. For structure eliminators they check a common
recursor application in both kernels. Proof scripts are checked by
[regeneration][adapter]. Private names and generated equation and
simplification lemmas are outside the source name tables.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiForwardS4.Thms
earlier=Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
t=tests/ssa/forward-s4
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-forward/{Clients,History,Examples}.lean "$t"/{Clients,Labels}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m +$earlier $deps"
python3 -B "$t/check_source.py"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 5 KrishnaswamiForwardS4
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

The replay walks the proof dependencies of the port, its comparison
and the clients. It rejects differing copies of any active dependency,
including generated equation lemmas. To check against further imports,
build them first, then append their module names to the replay command.
Use `+Topic` to add all the declarations of an SSA topic and its
implementation as roots. Additional `tests.ssa.…` modules are also
roots. Other imports supply records to check against this closure.

The [checker][check] defaults to fingerprints of the source compiler
exports. For direct comparison use a local Git store and separate
Lean 4.34.0 projects at `79f482db6a92dbb0509b36a24a5344ffa65aabf9`
and `85664de666a61232c550a7f2165b318791325720` respectively.

```bash
for proj in "$SSA_FIRST" "$SSA_FINAL"; do
  (cd "$proj" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwdStart +SSA.SC.Thread.PoolLazyS4)
done
python3 -B tests/ssa/forward-s4/check_source.py "$SSA_SOURCE" \
  --first-dir "$SSA_FIRST" --lean-dir "$SSA_FINAL"
```

This verifies parents, digests and 237 local build inputs per pin
and compares the compiler exports with both public import orders.
Add `--output NEW_DIRECTORY` to save the 13 regenerated modules
and both name tables. The independent comparison and clients do
not appear in the author tables.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[table]: krishnaswami-liberal-sound.md
[pe]: krishnaswami-unif-forward.md#partial-equivariance
[delta]: delta-forward-s4.tsv
[first]: forward-s4-names.tsv
[second]: forward-s4-85664de6-names.tsv
[api]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thms.lean
[state]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyFwd/Shared/Defs.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyFwdStart/Thms.lean
[stage]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyS4/Defs.lean
[chain]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyS4/Shared/Defs.lean
[newstage]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Labelled/PoolLazyS4/Defs.lean
[moves]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Labelled/PoolLazyFwd/Defs.lean
[comparison]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Comparison/Thms.lean
[clients]: ../../../tests/ssa/forward-s4/Clients.lean
[labels]: ../../../tests/ssa/forward-s4/Labels.lean
[audit]: ../../../tests/ssa/forward-s4/Audit.lean
[exporter]: ../../../tests/ssa/forward-s4/ForwardAudit.lean
[adapter]: ../../../tests/ssa/forward-s4/s4.py
[check]: ../../../tests/ssa/forward-s4/check_source.py
[replay]: ../../../tests/ssa/forward-s4/Replay.lean
