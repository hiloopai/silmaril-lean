# Probe chains and the continuation case of SC simulation

[Neel Krishnaswami][notice] proves two distinct results in *ssa-v2*.
At `77bedd6d` he derives the [original probe-chain conclusion][statement]
from his theorem on partial equivariance for known names. At
`4e6bef02` he proves the [continuation obligation][cont] of the
`c44d1a9d` forward simulation. A move that collects a round result
can be matched on the lazy side. The two other cases of forward
moves remain obligations at these pins.

```lean
module
import Silmaril.SSA.KrishnaswamiForwardGuard.Thms

#check SSA.V77bedd6d.SC.Pool.givenChainOk
#check SSA.V77bedd6d.SC.Pool.FwdRunOk
#check SSA.V4e6bef02.SC.Pool.exists_fresh_pairs
#check SSA.V4e6bef02.SC.Pool.fwdContStart
#check SSA.V4e6bef02.SC.Pool.fwdMoveContOk
#check SSA.V77bedd6d.SC.Pool.Comparison.move_of_env_thr
```

## Choose an import

Append one of these suffixes to `Silmaril.SSA.KrishnaswamiForwardGuard`.

| Suffix | What it gives |
| --- | --- |
| [`.Thread.PoolLazyS4Chain.Thms`][probe] | `givenChainOk` using the [known-name theorem][pe] |
| [`.Thread.PoolLazyS4.Thms`][run] | The revised move and run statements and `fwdMoveOk_of` |
| [`.Continuation.PoolLazyFwdCont.Thms`][proof] | The continuation theorem and its lemmas, independent of the new base guard and the known-name theorem |
| [`.Comparison.Thms`][compare] | Silmaril's two implications for callers of the move split |

## Which hypothesis disappeared?

The [earlier chain proof][chain] assumed `PEOkKn`. Krishnaswami's
`peOkKn` at `2d0080c6` supplies exactly that argument.
`SSA.V77bedd6d.SC.Pool.givenChainOk` inhabits
`SSA.V79f482db.SC.Pool.GivenChainOk`. Its **internal** hypotheses
still include `PEHyp`, refinement, fit, start and stop conditions,
support of the comparison tree, and the actual run and probes.
The excluded name must be known at the start and outside the
comparison support. The run must satisfy `sdDark`. Each subsequent
take fits and updates the sides. The last fitting move takes from
the pool side.

The [result client][probes] uses a continuation as this last move.
The collected value omits the tested name. A continuation could
not instead be an intermediate take. The [original partial
equivariance statement][false] remains refuted.

## Two disclosure tests at one move

The [updated split][moves] distinguishes the observer that is moving.
Both tests concern the actual real label `lb`.

| Case | Required guard |
| --- | --- |
| Base move of the liberal environment (`BsEnv`, related by `LRel NoRes`) | `CopyKept` **and** `Disjoint (θ • lb).given x.env.free` |
| Thread of the rest or continuation (`RsThr`) | If `TakesOut pre x (θ • lb)`, each corresponding label at the lazy result type, read by `τz`, gives no name in `x.env.free`. |

Only the first row changes at `77bedd6d`. A round can mention
a stand-in of the liberal environment which has yet to be made.
An old thread taking such a name could break `FwdAt.libFree` even
if the table copies were preserved. For a continuation the real
result can carry names that the common result omits. Testing the
whole real result there would strengthen the premise.

The [stage obligation][run] uses this edition's `FwdMoveOk`.
Its invariant must discharge the copy test and both disclosure tests.
The individual transition assumptions of the stage do not supply
these guards. Silmaril's `restrictBase` takes a proof of the earlier
base obligation and restricts it to the new inputs.
`move_of_env_thr` combines the new base obligation and the unchanged
rest-thread obligation with Krishnaswami's continuation theorem.

## How a result resumes the rest

The author proves the unchanged
`SSA.Vc44d1a9d.SC.Pool.FwdMoveContOk`. All its premises remain,
including `FwdHyp`, related states, matching observer and pool moves,
fit, freshness, the disclosure test, good results and the outbox
and real phase tests.

- After collection the round outbox is empty.
  `fwdCont_back_empty` rules out a second collection in this phase.
- Before collection the real rest is empty. The [product and
  cancellation lemmas][lem] explain the need for equality of the
  displayed part and the liberal environment's part at entry.
- The [start-case proof][start] chooses a stand-in for each name of
  the renamed continuation tree outside the seen, permanent and
  given names. `exists_fresh_pairs` gives distinct fresh names and
  an involution. The proof builds the lazy `LzThr.resume`, keeps
  the real-to-lazy renaming, and uses `PreStart.backStart` and
  `BackStart.inv` to establish the phase after collection.

The conclusion `FwdMoveTo` allows an unmarked suffix. The proof
uses an empty suffix. Silmaril's [standard-heap client][return]
constructs both returns and the real collection, discharges all
the premises and obtains this conclusion. Its result is unit and
the continuation returns 7. The separate [freshness client][clients]
instantiates the involution at two names.

## Limits at 4e6bef02

In `notes/concurrent/refinement.md` §4.15, seventeenth pass,
2(i)–(j), Krishnaswami diagnoses a problem with **held** private
lock copies. The lazy displayed part marks their cells as held even
when a cell has left the rest. The note describes two ways this
can invalidate the base or rest-thread case. It distinguishes
general formulas from the standard model's `Std.noHeld` property.
The suggested change to mark only free copies is outside this
edition. These are the author's diagnoses. This import contains
no Lean counterexample to either move obligation or to `Unif`.

The note also distinguishes the whole displayed part from the part
of the environment beneath the rest for invariant (I4). The former
can contain the rest's own share. Applying a fitting chain theorem
to a chain from the smaller part requires a frame argument.
`givenChainOk` alone does not supply it. At these pins `FwdStepOk`,
the other two move cases, `FwdRunOk` and full `Unif` are unproved.

## Provenance and checks

The [manifest][delta] lists eleven paths across six revisions from
`2d0080c6` through `4e6bef02`. Under `lean/SSA/SC/Thread/`,
the first Lean revision changes `PoolLazyFwd`, `PoolLazyS4` and
`PoolLazyS4Chain`. The second adds `PoolLazyFwdContLem`,
`PoolLazyFwdContStart` and `PoolLazyFwdCont`. The [first][first]
and [second][second] name tables include the unchanged entry and
chain lemmas and record the first public owner of each declaration.
Krishnaswami credits an independent reading of his design and
model assistance in proving his continuation statement. Silmaril
supplied the adapter, comparison API and clients.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiForwardGuard.Thms
t=tests/ssa/forward-guard
clients=(tests/ssa/lazy-back-start/Examples.lean
         tests/ssa/unif-forward/{Clients,History,Examples}.lean
         tests/ssa/forward-s4/{Clients,Labels}.lean
         tests/ssa/forward-chain/{Clients,Examples,Takes}.lean
         "$t"/{Clients,Return,Probes}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
earlier=Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLazyFwdStart.Thms
pe=Silmaril.SSA.KrishnaswamiPEProved.Thms
make check CHECK_TARGETS="+$m +$earlier +$pe $deps"
python3 -B "$t/check_source.py"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tests/ssa/krishnaswami/ClosureAudit.lean 6 KrishnaswamiForwardGuard
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for f in "${clients[@]}"; do
    mkdir -p "$tmp/$(dirname "$f")"
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/${f%.lean}.olean" "$f"
  done
  lake env lean -DautoImplicit=false -DwarningAsError=true --run \
    tests/ssa/forward-s4/Replay.lean +KrishnaswamiForwardChain +KrishnaswamiForwardGuard \
    tests.ssa.«forward-chain».{Clients,Examples,Takes} tests.ssa.«forward-guard».{Clients,Return,Probes} "$pe"
)
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit][audit] checks 106 and 124 public declarations
respectively, plus ten compiler auxiliaries. It compares types and
data values, recursor rules and proof references. It checks the
two dependencies of the chain proof and the isolation of the
continuation import. For the treatment of generated declarations
see the [shared exporter][exporter].

The [checker][checker] defaults to fingerprints of the original
compiler exports. For a direct comparison use a local Git store and
Lean 4.34.0 projects at `77bedd6d476ff1e4d0703cf224f424498ba00d88`
and `4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8`.

```bash
for proj in "$SSA_GUARD" "$SSA_CONT"; do
  (cd "$proj" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwdStart +SSA.SC.Thread.PoolLazyS4Chain)
done
(cd "$SSA_CONT" && lake --no-cache build +SSA.SC.Thread.PoolLazyFwdCont)
python3 -B tests/ssa/forward-guard/check_source.py "$SSA_SOURCE" "$SSA_GUARD" "$SSA_CONT"
```

This checks the commit interval, digests and 251 and 254 build inputs
respectively, [regenerates][adapter] 14 modules and both tables,
then checks each original export against both public import orders.
The adapter uses explicit inherited parameters where needed and
reduces the specific continuation's given names directly to avoid
redeclaration of equations for imported labels.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[chain]: krishnaswami-forward-chain.md
[statement]: ../../../Silmaril/SSA/KrishnaswamiForwardS4/Thread/PoolLazyS4/Shared/Defs.lean
[cont]: ../../../Silmaril/SSA/KrishnaswamiForwardChain/Phase/PoolLazyFwd/Defs.lean
[pe]: ../../../Silmaril/SSA/KrishnaswamiPEProved/Thread/PoolSidesPERun/Thms.lean
[false]: krishnaswami-pe-known.md#why-the-original-claim-fails
[probe]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Thread/PoolLazyS4Chain/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Thread/PoolLazyS4/Defs.lean
[moves]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Thread/PoolLazyFwd/Defs.lean
[proof]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Continuation/PoolLazyFwdCont/Thms.lean
[lem]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Continuation/PoolLazyFwdContLem/Thms.lean
[start]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Continuation/PoolLazyFwdContStart/Thms.lean
[compare]: ../../../Silmaril/SSA/KrishnaswamiForwardGuard/Comparison/Thms.lean
[probes]: ../../../tests/ssa/forward-guard/Probes.lean
[clients]: ../../../tests/ssa/forward-guard/Clients.lean
[return]: ../../../tests/ssa/forward-guard/Return.lean
[delta]: delta-forward-guard.tsv
[first]: forward-guard-77bedd6d-names.tsv
[second]: forward-guard-4e6bef02-names.tsv
[checker]: ../../../tests/ssa/forward-guard/check_source.py
[adapter]: ../../../tests/ssa/forward-guard/guard.py
[audit]: ../../../tests/ssa/forward-guard/Audit.lean
[exporter]: ../../../tests/ssa/forward-s4/ForwardAudit.lean
