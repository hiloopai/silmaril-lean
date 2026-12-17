# Counting steps in the SC backward simulation

[Neel Krishnaswami][notice] proves that a backward simulation can
preserve an infinite run when **pool steps as well as marked observer
moves count**. His theorem requires a marking that holds and matching
displayed tokens at every reachable source state. The earlier result
for infinitely many marked moves is still available.

This edition of *ssa-v2* is
`710257e12e8dac0ef061768bb347ce4983dafd56`. See
`notes/concurrent/refinement.md` §4.15, especially lines 5446–5460
on the fifteenth pass. Krishnaswami credits model assistance with
the proofs of his statements and the extension to a marking parameter.
The [comparisons][api], [clients][clients] and [examples][examples]
are Silmaril additions.

The [next edition](krishnaswami-unif-forward.md) covers forward
entry, finite backward simulation and tight observer moves.

```lean
module
import Silmaril.SSA.KrishnaswamiUnifCounting.Thms

open SSA.V710257e1.SC.Pool

#check LzBackT.env_eq
#check BackStayAt
#check back_live_of
#check back_live
#check back_live_start
#check Comparison.move_at_false
```

## Choose the run theorem

For a system `S`, [`SSA.V6807f849.Sys.live S`][live] keeps the same
finite reachability and also admits each pool step as a marked move.
A path with only steps can witness live infinitude.

| Theorem | Input | Output |
| --- | --- | --- |
| [`back_live_of`][seq] | A ghost-annotated path with arbitrarily late steps or marked moves, the two simulation laws, one list valid along the path, pointwise marking, safety, empty outboxes, knowledge, displayed tokens and invariant, and a related target at index zero | Live infinitude of that target |
| [`back_live`][run] | `BackHyp`, source live infinitude, initial knowledge and invariant with empty ghost, and the four reachable-state conditions below | A list admissible initially, with live infinitude for **every** target related at this list |
| [`back_live_start`][entry] | `BackHyp`, `BackStart`, source live infinitude, the four conditions and preservation of the marking under permutations fixing `G` | An admissible list and a related, known target with an exact free set and live infinitude |

For every state `v` reachable in the source system, including the start,
the last two theorems require all of the following.

- The base state is marked, `F (lzOf v.2.2).env.env`.
- The source pool outbox is empty.
- The source pool satisfies `SafeActs M`.
- `ShownAt` holds. The visible tokens agree with the lazy state's tokens.

The preservation law `hFeq` says that if `π` fixes `G` pointwise and
`F q`, then `F (π • q)`. The proofs of `BackStart.target` and
`BackStart.target_ok` use it for knowledge of the constructed target.
It is absent from `back_live`, which takes a related target as input.

The client `liveAtRenamedRest` also assumes that no running source
thread has a result in the old observer's outbox. It uses `target_ok`
to specify the target pool as `(bdPerm bs • x.pool).withTbl σ.toTbl`.
For that same list and pool the liberal state satisfies `LibOk`,
retains the marked base state and has the transferred live run.

## How the transitions match

[`Env.lazyOf M sem E G Rs F`][back] uses the liberal observer of `E`
at `F : E.Q → Prop`. The lazy layer reads `F` on the enclosed base
state. `BackInv` still has 47 fields and `BackHyp` is unchanged.
[`LzBackT.env_eq`][seq] proves that related states have **equal base
states**. This lets the proof use the source marking on the target.

- A source pool step can be matched by one liberal move to a related
  successor. The matching move can be unmarked. It can also be marked if
  `F` holds at the base state. The client `bothMarks` checks that
  the **same successor** works for both flags.
- An unmarked source move may leave the target unchanged. For example,
  [`BackStayAt`][cases] handles putting a private copy. A source move
  may instead become one pool step, with `F` required if the move
  was marked, or one observer move with the original mark.
- [Before the first continuation][pre], an inherited liberal move
  keeps its mark. The continuation case has `acc = true → F o.env`.
  The lazy observer still has the [two earlier guards][guards].

The [earlier simulation](krishnaswami-liberal-join.md) required
finite reachability for a source step and a marked move somewhere
along the matching run for a marked source move. Silmaril proves
`Comparison.step_at_false` and `Comparison.move_at_false` directly
from the new obligations with `F := fun _ => False`. A marked move
then cannot become a pool step. `Comparison.entry_at_false` gives
both directions of the identification of the entry conditions.

Use `back_inf_of`, `back_inf` or `back_inf_start` at this false
marking for a run with infinitely many marked moves. Inherited marks
can still count. These results are separate from `back_live`, whose
reachable-state marking hypothesis would fail at the start.

## What the hypotheses exclude

At an ordinary lazy state `ShownAt` holds by definition. At a middle
state of a binding, it compares the displayed resource's tokens with
those of the state stored for the next quiet move. A pool step leaves
the observer state unchanged. The author's `shownAt_of_seq` uses
arbitrarily late marked moves. Live infinitude alone does not supply
such moves.

The independent client `noLaterMove` uses the quiet-move argument
in `lean/SSA/SC/Thread/PoolLazyBackOk.lean`. If the displayed tokens
disagree, the observer state stays fixed and **no state reachable
from there admits an observer move**. This does not establish that
such a state is reachable from a valid entry.

The [standard-heap examples][examples] exercise the distinction.

- `markedEntry` and `markedTarget` use a nonconstant, equivariant
  marking that selects the empty base resource. They construct a
  related target for a nonempty binding list.
- `outboxAfterReturn` takes a real step from this entry. It changes
  the empty source outbox to one containing a result. The entry
  conditions alone do not guarantee empty outboxes on the run.
- `exceptionalMiddle` uses a run token to exhibit a state where
  `ShownAt` fails. This example constructs the middle state directly.

The port does not establish `ShownAt` throughout the stage, preservation
of the halted-state marking, a `back_reach` theorem, full `Unif` or
autonomous divergence of the recipient. The separate
[liberal-join counterexample](liberal-join-counterexample.md) concerns
the merge of a liberal observer back into a pool, a different obligation.

## Reproduce the comparison

The [digest table][delta] records all 31 paths changed since
`6807f84994b3fcea242231f64cc8f6ebc6d1246e`. They comprise 27
SC thread modules, the layout and three notes. `PoolLazyBackAux`
only gains a section variable. Its declarations keep their earlier owners.

The [name table][names] covers 251 explicit declarations. Of these,
183 keep their earlier owners and 68 have names under
`SSA.V710257e1.SC.Pool`. Five of the latter are new in the source.
They are the five author declarations in the import example above.
The revised `BackStart` and `PreStart` also generate 37 projections,
two constructors, two recursors and six helpers. Earlier editions
retain the generated declarations of shared types.

The [compiler comparison][audit] checks 298 entries and 15 auxiliaries,
including universe parameters, types, data values and recursor rules.
It checks the 53 split author theorem references and the three
independent comparison theorem references. It uses the preceding
edition's finite-set, eliminator and domain-proof adaptations. The
false-marking knowledge premises in `back_inf_of` and `back_inf`
select the new permutation action explicitly. The heap proof reduces
one concrete branch of the index maps without regenerating their earlier
equations. The audit compares theorem **statements**. Regeneration checks
the adapted proof scripts and kernel replay checks the compiled proofs.

Run from the Silmaril root with Bash.

```bash
set -eu
m=Silmaril.SSA.KrishnaswamiUnifCounting.Thms
t=tests/ssa/unif-counting
clients=(tests/ssa/lazy-{seen,back,back13,inv,back-ok,back-start}/{Clients,Examples}.lean
         tests/ssa/standard-lazy-back/Clients.lean tests/ssa/liberal-join/{Clients,Examples}.lean
         "$t"/{Clients,Examples}.lean)
deps=$(awk '/^import Silmaril\./ {print "+" $2}' "${clients[@]}" | sort -u | xargs)
make check CHECK_TARGETS="+$m $deps"
python3 -B "$t/check_source.py"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 26 KrishnaswamiUnifCounting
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

The [offline checker][check] compares both import orders to the
source fingerprint. To repeat the direct compiler comparison, set
`SSA_SOURCE` to a local Git store with both pins and `SSA_LEAN` to
the Lean project at `710257e1` with its pinned dependencies.

```bash
(cd "$SSA_LEAN" && lake --no-cache build +SSA.SC.Thread.PoolLazyPreStart)
python3 -B tests/ssa/unif-counting/check_source.py "$SSA_SOURCE" --lean-dir "$SSA_LEAN"
```

The checker verifies 217 source build inputs and the dependency revisions.
It [regenerates][adapter] 56 split modules and the table, checks the
183 retained scripts and accounts for 376 private helpers. Add
`--output NEW_DIRECTORY` to save the verified regeneration. The
original Lean 4.34.0 project emits linter warnings. The Silmaril
build treats warnings as errors.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thms.lean
[clients]: ../../../tests/ssa/unif-counting/Clients.lean
[examples]: ../../../tests/ssa/unif-counting/Examples.lean
[live]: ../../../Silmaril/SSA/KrishnaswamiLiberalJoin/Run/SysLive/Thms.lean
[seq]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyBackRun/Thms.lean
[run]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyBackOk/Thms.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyBackStart/Thms.lean
[back]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyBack/Defs.lean
[cases]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyBackCase/Defs.lean
[pre]: ../../../Silmaril/SSA/KrishnaswamiUnifCounting/Thread/PoolLazyPre/Thms.lean
[guards]: krishnaswami-lazy-back-ok.md#which-observer-moves-survive
[delta]: delta-unif-counting.tsv
[names]: unif-counting-names.tsv
[audit]: ../../../tests/ssa/unif-counting/Audit.lean
[check]: ../../../tests/ssa/unif-counting/check_source.py
[adapter]: ../../../tests/ssa/unif-counting/counting.py
