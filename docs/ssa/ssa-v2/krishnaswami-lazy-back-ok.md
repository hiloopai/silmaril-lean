# Transferring an infinite marked run out of the lazy SC observer

[Neel Krishnaswami][notice] proves the backward simulation (S6) in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15, “In Lean, of the
fourteenth pass,” at `292a06459da26711d8b4d83684745d756f962404`.
He credits model assistance on the proofs of his case statements.
This release adapts his Lean modules under `lean/SSA/SC/Thread/`.
Silmaril adds the [comparison of observers][comparison], clients and audits.

**One prediction list works for every related target start.** To actually
obtain a target run, the caller still needs a start related at that list.
The [fifteenth pass at `2e3b0cdc`](krishnaswami-lazy-back-start.md)
constructs one under explicit entry conditions.

```lean
module
import Silmaril.SSA.KrishnaswamiLazyBackOk.Thms

open SSA.V292a0645.SC.Pool

#check BackHyp
#check backInvOk
#check backStepOk
#check backMoveOk
#check back_inf
#check Comparison.rest_iff
```

## Using the theorem

The [statement of `back_inf`][ok] takes a pool beside `Env.lazyOf` at
state `u`. Supply the following.

- `BackHyp M sem E fz own G` for the model, old observer and result map.
- `Inf u`, meaning a run with infinitely many marked moves.
- Empty pool outboxes and `SafeActs` at **every state reachable from
  `u`**. Each action must be safe on the thread's own part.
- `Known` at `u` and `BackInvAt` there with empty history `Pc`.

The conclusion gives `bs` with `PrAt bs` at the initial lazy state.
For **every** target triple `(D', σ', x')` in `LzBackT` at that list
and empty history, the rest beside `Env.liberal M sem E (fun _ => False)`
has `Inf (D', σ', x')`. The [client `runFromRelated`][clients] shows
how a construction for every admissible list yields a target and its run.

### What the proof supplies

| Author theorem | Role |
| --- | --- |
| `backInvOk` | Preserves the source invariant with known names, visible tokens before and after, safe actions before, and empty outboxes before and after. |
| `backStepOk` | Matches a pool step by finite reachability from a related target. |
| `backMoveOk` | Matches an observer move by a finite path. A marked source move requires a marked target move on the path. |
| `shownAt_of_seq` | Uses the later marked moves to show that the token component agrees with the one displayed by the lazy state, even at an intermediate binding state. |

The [proof][body] lifts the run to a sequence with the history of created
entries. The initial `bdWait` clause and empty outboxes allow
`prAt_of_seq` to give a common list. The proof propagates `Known` and
the invariant, then applies [`back_inf_of`][run]. Callers of `back_inf`
need neither an externally chosen list nor separate proofs of the three
transition propositions.

### What remains conditional

The [16 fields of `BackHyp`][relation] require the resource law `W1`,
persistence, locality, no invention of names and equivariance for actions,
equivariance for formulas and the result map, `ValSwap`, five laws for
`own`, `TokNamed`, `TokSame` and `E.Named G`. Ownership must commute
with permutations, lie within support, grow by inclusion on joins, be
bounded by the union on joins and grow only by made names on actions.

The source invariant has 50 fields. The 16 additions cover parking,
private keys, separation from waiting and free names, and the old
observer’s pool and tokens. Neither a standard instance of `BackHyp`
nor the initial invariant or existence of a related target is proved by
this port. The [client `sameTarget`][clients] shows that the target
relation at identical inputs agrees definitionally with the
[earlier one](krishnaswami-pool-lazy-inv.md). This allows reuse of the
[independent entry construction](lazy-target.md) when its hypotheses
hold. The stronger source invariant still needs an entry proof.
The forward simulation (S5), partial equivariance, full `Unif` and
autonomous divergence are outside this result.

## Which observer moves survive?

The [revised rest layer][observer] checks two conditions on **every**
move, including one inherited from the old observer.

1. The reported learned names `N` lie in the next state's `seen`.
2. If the label is `.node (.stop a p)`, stripping tokens at the **current**
   state's private keys leaves `p` unchanged.

The outgoing thread constructor `LzThr.out` also checks the stop on
the thread's own label. The independent [`Comparison.rest_iff`][comparison]
proves that the two listed conditions suffice on any older rest move.
It uses `LRel` to transfer the stop check between the two node labels.
The old rest layer at `4648594c` still has its `SSA.V2a3fbcd1` owner.

The [examples][examples] separate the guards. A marked quiet move can
report key 1 exactly when it has already been seen. A stop with no learned
names can still fail because its payload contains a handle at private key 1.
Both moves exist in the older rest layer. These tests use a permissive
observer and a custom token predicate on the standard action signature.
They make no claim about reachable standard states. For the stop guard
alone, see the independent [preservation proof from fitting starts](lazy-stop-origin.md).

## Source coverage and reproduction

The [26-path delta][delta] from `4648594c6300d96144a76f874f32d20dd76526cc`
records SHA-256 hashes of the Lean and note changes. The 21 changed or
new thread modules and three unchanged dependents (`PoolLazyBackHeap`,
`PoolLazyBackLem`, `PoolLazyProph`) are reachable from the new import.
The source umbrella and layout and the three note files are inventoried.

The [name table][names] maps 186 explicit public declarations, 31
constructors, 96 projections, 15 recursors and two derived instances.
159 entries use the new owner and 171 keep an earlier one. The two
index functions get fresh names to isolate compiler-generated equations.
[`indexMaps`][clients] proves equality with both older functions by
reflexivity. The index types, history, prediction and lazy state stay shared.

The [generator][gen] splits statements from proofs, qualifies names,
updates tactics and uses a [parameter table][params] for unused proof
parameters. It retains all public hypotheses and adapts 561 private
helpers. The [compiler comparison][audit] checks public types, data
values, recursor rules, 27 auxiliary declarations and the 134 split
author proofs plus Silmaril's comparison. It checks ownership and proof
references in both import orders. It compares structural terms after
renaming, erasing metadata and normalizing finite-set union and
intersection, three eta-expanded proof fields and lifted decidable
equality proofs. It compares theorem statements across compilers.
The [joint replay][replay] separately checks proof bodies in the kernel.

Run in Silmaril from the repository root using Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiLazyBackOk.Thms
t=tests/ssa/lazy-back-ok
clients=(tests/ssa/lazy-{seen,back,back13,inv,back-ok}/{Clients,Examples}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 -B "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 24 KrishnaswamiLazyBackOk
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

The offline check uses pinned fingerprints. For a direct comparison,
set `SSA_SOURCE` to a local Git store containing both revisions and
`SSA_LEAN` to the matching Lean 4.34.0 project at `292a0645` with
its dependencies installed.

```bash
(cd "$SSA_LEAN" && lake --no-cache build +SSA.SC.Thread.PoolLazyBackOk)
python3 -B tests/ssa/lazy-back-ok/check_source.py "$SSA_SOURCE" --lean-dir "$SSA_LEAN"
```

The [checker][check] verifies the changed blobs, 212 source build inputs
and the manifest revisions. It regenerates the 56 split modules and the
name map byte for byte, compares 101 retained declaration scripts between
pins and runs the export in both projects. Add `--output NEW_DIRECTORY`
to save the verified regeneration. The original project emits linter
warnings. Silmaril builds with warnings treated as errors.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[ok]: ../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBackOk/Thms.lean
[body]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBackOk.lean
[relation]: ../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBack/Defs.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazyBackRun/Thms.lean
[observer]: ../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thread/PoolLazy/Defs.lean
[comparison]: ../../../Silmaril/SSA/KrishnaswamiLazyBackOk/Thms.lean
[clients]: ../../../tests/ssa/lazy-back-ok/Clients.lean
[examples]: ../../../tests/ssa/lazy-back-ok/Examples.lean
[delta]: delta-pool-lazy-back-ok.tsv
[names]: pool-lazy-back-ok-names.tsv
[gen]: ../../../tests/ssa/lazy-back-ok/generate.py
[params]: ../../../tests/ssa/lazy-back-ok/parameters.tsv
[audit]: ../../../tests/ssa/lazy-back-ok/Audit.lean
[check]: ../../../tests/ssa/lazy-back-ok/check_source.py
[replay]: ../../../tests/ssa/lazy-back-ok/Replay.lean
