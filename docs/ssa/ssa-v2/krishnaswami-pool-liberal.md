# Preparing a loop step and reserving names

[Neel Krishnaswami][notice] formalized two parts of the SC pool
argument in *ssa-v2*, revision
`c93ed2c83d55637022dc372f55ffaeef75a74928`. In
`notes/concurrent/refinement.md` §4.15, ninth pass, he credits
model assistance on proofs of his statements. Silmaril supplies the
[split headers][api], examples and comparison.

```lean
module
import Silmaril.SSA.KrishnaswamiPoolLiberal.Thms

#check SSA.SC.Pool.Colours.step_adv
#check SSA.SC.Pool.Env.liberal
#check SSA.SC.Pool.Env.Named.liberal
#check SSA.SC.Pool.liberal_start
```

## Which readings take the step?

The loop root can already be ready to step in the whole pool while
the last [reading](krishnaswami-pool-colours.md) still has a return
to process. [`Colours.Adv M sem E c t u L L₁`][adv] records finitely
many boundaries at **one whole state** `u`.

- `refl` keeps the list.
- `snoc` processes feedback (`inr`), appends the next reading at its
  start and continues.
- `fin` processes an exit (`inl`) and ends the advance.

Both boundaries carry the reading's return and continuation transitions
(`W3r.a` and `W3r.b`). `Adv.starts` says that the old ordered starts
are a prefix of the new ones. The previous last endpoint can change.

The [preparation theorems][steps] assume the same laws as
`Colours.snoc`. These include W1, persistent actions, equivariance,
no invention, permutation stability of the semantics, support of the
body, invariance of the mark under permutations fixing the initial names,
the stop-token law and run validity for **every** supported feedback
pair in the post at any enlarged name set.

With `Rounds` and `Colours`, `ready` requires that the whole root
is not at bottom with any part. It finds an advance preserving both
invariants and excluding every return of the root in the last reading.
`Tree.dagger_ne_bot` supplies a finite silent path through immediate
feedback. `ready_silent` consumes such a path ending at a body that
cannot immediately feed back again.

`step_adv` takes a fit, an actual thread step and freshness of the
made names against the known names and the support of the whole
model state (`z.1`).
For a root step, the step rules out bottom. For another thread the
proof takes `refl`, since a reading's returning thread must be the
root. The position-by-position correspondence of `Colours.step`
runs **from the prepared list** `L₁` to the post-step list. A reading
either takes the step or sees it as a move of its environment.
The earlier guarded theorem remains available.

## What does the liberal environment show?

The [state `LibSt`][lib] contains an auxiliary pool with its own
table, the combined part `prod`, an underlying observer state
`env`, unused stand-ins `free` and private keys `priv`.
`SSA.FMap.without` deletes keys. `stripTok priv prod` hides the
handles, lock cells and run tokens at those keys. It leaves the
heap and the values at other keys alone.

Write `B` for the names made internally, `N` for the names learnt,
`V` for `free` and `P` for `priv`. Both thread rules require a
common finite support of the auxiliary pool and the underlying
observer state disjoint from `B ∩ V`, and a product of the new
pool parts with the observer's part.

| Move | Announced / learnt | New free / private | Label and mark |
| --- | --- | --- | --- |
| `LbThr.out` from `BStep` | `B \ V` / `N` | `V \ B` / `P` | Original label, with `l.made = ∅`. A true mark requires `F x.env`. |
| `LbThr.own` from `Step` excluding model actions | `B \ V` / `N` | `V \ B` / `P ∪ B` | Quiet. The same mark condition applies. |
| Inherited `BsEnv` | As in `BsEnv` | `V` / `P` | Label and mark of the `BsEnv` move. |

A name can thus be learnt even when no name is announced. The
[proof of namedness][laws] uses `LibSt.supports_iff`: every support of
the entire state contains both sets. `LbThr.made` bounds the support
of the new state and label by the old support, the announced names
and `l.given`. `Env.Named.liberal` requires the machine and semantic
laws above, namedness of `E` and stability of `F` under permutations
fixing the naming set. It needs no loop premise.

At `LibSt.start` the pool, table and both sets are empty.
`liberal_part_start` recovers the original part. `liberal_start`
gives a **forward** system simulation from `E` using this embedding.
`Start.liberal` transports a named start under the namedness laws.

These results cover the rounds before a step and the liberal
environment (L1). They establish neither a converse for arbitrary
liberal states nor a confinement invariant for tokens held by `E`.
Pool uniformity remains open at this pin.

## Examples and controls

The [round client][rounds] starts with the
[standard-heap fork](krishnaswami-pool-colours.md#a-fork-across-a-boundary).
`twoBoundaries` constructs a feedback followed by an exit while the
child stays in the first reading. `readyChanges` rules out an
unchanged list as the result of preparation. `advanceAndPublish` invokes
`step_adv` directly at feedback, where the old guard fails, and
tracks the ordered starts through publication. An always-returning
feedback body has bottom as its loop.

The [observer client][observer] lifts that fork beside the empty
observer. A separate synthetic state places the forking parent
**inside** the observer. Reserving 1 and 2 hides the announcement
of 1. Reserving only 2 announces 1. Both forks learn 1, leave 2
free and hide an actual handle at 1 in the product. Namedness
transports the support `{0, 1, 2}` through the reserved fork.
The internal return puts the handle in the outbox. These states are supplied
directly. There is no claim that the empty start reaches them.

The tests reject a forbidden mark, deficient supports and a
fork-making internal label. A [downstream client][controls] also
checks the three token maps and an inherited marked move with a
false internal mark predicate.

## Correspondence and checks

The [inventory](delta-pool-liberal.tsv) gives the seven changed paths
and SHA-256 hashes against parent
`152e0b8d7b75e24dc87f992e0e7a1d6d2f182ed9`, where Krishnaswami
discusses the ninth pass. The Lean tree at `c93ed2c8` is
`5633529a2e7e2f67bbaa60613b51a20dd8bc0432`.
Both files are in `lean/SSA/SC/Thread/`. All 128 imported SSA
files and the three build inputs match the colours pin `e274cab7`.
Add the 18 identity prefixes of the [name overlay](pool-liberal-names.tsv)
after the [colours overlay](pool-colours-names.tsv). The type
`SSA.Pool.Env` keeps its old name. Use the explicit call
`SSA.SC.Pool.Env.liberal M sem E F`.

The [checker][checker] restores dependency names, field notation
and proof names, then checks the 32 declaration scripts including
section parameters. The [compiler audit][audit] compares 46 signatures
with universes and binder kinds, four definition values, three instances,
five projections, three recursors and the three inline theorem values.
Lean lifts three proof fields from `FMap.without` and `LibSt.instMulAction`.
The audit contracts eta-expansions of those three applications and
compares the auxiliary proof types.
The two compilers spell finite-set union and intersection differently
(`Union` and `Inter` versus `Max` and `Min`). The audit compares
the instance and projection values, constructor types and auxiliary
proof types behind both operations.
For the 19 split proofs it checks exact forwarding and unique owners.
Their cross-version comparison is of scripts and types. Kernel replay
checks the elaborated proofs.

Run from the Silmaril root in Bash. The temporary directory holds
the client objects for downstream imports and replay.

```bash
set -eu
t=tests/ssa/krishnaswami
m=Silmaril.SSA.KrishnaswamiPoolLiberal.Thms
deps=$(awk '/^(public )?import Silmaril\./ {print "+" $NF}' "$t/PoolColours.lean" | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 "$t/check_pool_liberal.py"
lake env lean --run "$t/ClosureAudit.lean" 2 KrishnaswamiPoolLiberal
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for n in PoolColours PoolColoursAdv PoolLiberal PoolLiberalControls; do
    lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/$n.olean" "$t/$n.lean"
  done
  lake env lean --run "$t/PoolLiberalAudit.lean" clients
  lake env leanchecker --fresh tests.ssa.krishnaswami.PoolLiberalControls
)
node "$t/check_docs.cjs"
```

The default comparison uses fingerprints from the author sources and
compiler export. For direct comparison, set `SSA_V2` to a local Git
store with the three named revisions and the build inputs at the pin.
Build `lake build +SSA.SC.Thread.PoolColoursAdv +SSA.SC.Thread.PoolLiberal`
in its `lean/` directory on Lean 4.34.0. Run
`python3 tests/ssa/krishnaswami/check_pool_liberal.py "$SSA_V2"`
from Silmaril to check the Git delta, input bytes and both compiler exports.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiPoolLiberal/Thms.lean
[adv]: ../../../Silmaril/SSA/KrishnaswamiPoolLiberal/Thread/PoolColoursAdv/Defs.lean
[steps]: ../../../Silmaril/SSA/KrishnaswamiPoolLiberal/Thread/PoolColoursAdv/Thms.lean
[lib]: ../../../Silmaril/SSA/KrishnaswamiPoolLiberal/Thread/PoolLiberal/Defs.lean
[laws]: ../../../Silmaril/SSA/KrishnaswamiPoolLiberal/Thread/PoolLiberal/Thms.lean
[rounds]: ../../../tests/ssa/krishnaswami/PoolColoursAdv.lean
[observer]: ../../../tests/ssa/krishnaswami/PoolLiberal.lean
[controls]: ../../../tests/ssa/krishnaswami/PoolLiberalControls.lean
[checker]: ../../../tests/ssa/krishnaswami/check_pool_liberal.py
[audit]: ../../../tests/ssa/krishnaswami/PoolLiberalAudit.lean
