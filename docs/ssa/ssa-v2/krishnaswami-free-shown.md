# Which lock cells does the lazy SC environment show as held?

[Neel Krishnaswami][notice] revised the lazy observer in *ssa-v2* at
`e2a996fe3f3f08d3454da360d261b7ca5561746a`. A held share of a lock
can leave the rest of the pool while the rest’s own table still records the
lock as held. Marking the product cell as held just because the table has
an entry would then misreport ownership. See `notes/concurrent/refinement.md`
§4.15, seventeenth pass, (i) and (k)–(l).

Use the [new header][root] and **apply the observation explicitly**.
The state type is shared. Field notation `x.shown` still calls
`SSA.V2a3fbcd1.SC.Pool.LzSt.shown`.

```lean
import Silmaril.SSA.KrishnaswamiFreeShown.Thms

#check SSA.Ve2a996fe.SC.Pool.LzSt.shown
#check SSA.Ve2a996fe.SC.Pool.LzSt.shown_cell_val
#check SSA.Ve2a996fe.SC.Pool.back_reach
#check SSA.Ve2a996fe.SC.Pool.fwdMoveContOk
```

## Reading a cell

[`LzSt.shown x`][observer] strips the tokens at the keys of `x.priv`.
It marks the cells at keys in `x.pool.lk.dom \ x.priv` whose entry
is free. The [lookup lemmas][cells] give the following cases.

| Key | Cell in the part shown |
| --- | --- |
| In `x.priv` | Absent, regardless of the table |
| Outside `x.priv`, with a free entry | The product cell with its held bit set, if a cell exists |
| Outside `x.priv`, with a held entry or no entry | The product cell unchanged, including its held bit |

`shown_cell` takes the entry equality, `e.2.isHeld = false` and
exclusion from `priv`. `shown_cell_nf` allows a missing entry.
`shown_start` recovers the initial part and `shown_smul` gives
equivariance. Silmaril’s [cell tests][cases] separate the two functions
on a constructed state. They make no reachability claim about that
state or the two runs discussed by Krishnaswami.

## What carries over

The [preceding edition][guard] is
`4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8`. At the new pin only
`LzSt.shown` changes its definition directly. In particular, the old
`LzSt`, `PrAt`, `LzBackT`, `BackHyp` and `FwdHyp` keep their owners.
The new `LzThr`, `BackInv`, `BackStart`, `PreStart` and `FwdAt`
refer to the new observation, directly or through the lazy environment.
Identically worded statements using these relations must be read at
their own revision.

- [Backward rules][back] for invariants, steps and moves use the same
  model hypotheses. [Finite reachability][reach] needs no reachable
  result, safe actions, token agreement at every reachable state,
  initial known names and invariant, and a prediction at the endpoint.
  It transports reachability from each related target.
- `back_inf` transfers infinitely many marked moves with the false
  state marking. `back_live` counts pool steps as well, and requires
  both the marking and token agreement throughout reachability.
  The [entry][start] and [prefix][prefix] rules specify the additional
  facts needed to construct a target.
- Krishnaswami proves [forward entry][entry] and the
  [continuation case][cont]. [`fwdMoveOk_of`][moves] still needs the
  environment and thread cases. Its base-move guard requires
  `CopyKept` and freshness of the renamed label’s given names.
  The thread-side guard tests the label read at the lazy result type
  when `TakesOut` holds.

The [forward step and move obligations][rel] and [whole-stage
obligation][s4] retain their full hypotheses. This pin does **not**
prove `FwdStepOk`, `FwdMoveEnvOk`, `FwdMoveThrOk` or `FwdRunOk`.
The notes discuss further case work. No general forward simulation or
full `Unif` follows here, and the soundness rules still require `hU`.

For later proofs of lock creation and detach by a thread of the rest,
see the [forward thread cases](krishnaswami-forward-threads.md).

## Authorship and verification

Krishnaswami supplied the definitions and proofs in
`lean/SSA/SC/Thread/`. His commit credits Claude Fable 5.2 and
Claude Opus 5.5. He attributes the backward and prefix proof repairs
and the forward entry repair to Opus. He attributes the two repairs in `PoolLazyFwdContLem.lean` to hand proof. The two file-private lemmas `out_node` and `out_prod` in
`PoolLazyBackInvThr.lean` now demand the cell condition only at
free copies. Silmaril adapted the imports and proof layout and added
the [clients][clients], tests and checks. The clients instantiate
the [standard backward hypotheses][standard] and assemble the
guarded forward move rule from the two remaining cases.

The [input inventory][inputs] gives Git blob IDs at both pins. The Git
tree of `lean/` at the new revision is `83d12050125fc99ec6bd3e68cc18fa79ce39ab47`.
The Lean diff touches 16 files, with 137 lines added and 78 removed.
The signature and definition dependencies cross 36 modules.
One [prefix map][map] redirects the affected names. Each topic has a
`Silmaril.SSA.KrishnaswamiFreeShown.Thread.<stem>.Thms` header.
The earlier imports and proofs remain available.

From the repository root with its dependencies already installed, run

```sh
bash tests/ssa/free-shown/check.sh
```

The [check][check] compares both import orders with the recorded
Lean 4.34 export. It checks 242 declarations with source locations,
19 generated records and 606 uses of named theorems through local
proof helpers. Structure eliminators are compared via kernel-checked
recursor applications. The [replay][replay] checks the hidden proofs,
owners and transitive axioms. The shell command also elaborates
both editions in generated clients and runs `leanchecker --fresh`.

To regenerate the split files in memory, check the original compiler
export and repeat both cumulative comparisons, supply a local Git
store and both built Lean 4.34 projects. The checks do not fetch
source or dependencies.

```sh
bash tests/ssa/free-shown/check.sh "$SSA_GIT" \
  --lean-dir "$LEAN_E2A996FE" --previous "$LEAN_4E6BEF02"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thms.lean
[observer]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazy/Defs.lean
[cells]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyBackAux/Thms.lean
[back]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyBackOk/Thms.lean
[reach]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyBackReach/Thms.lean
[start]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyBackStart/Thms.lean
[prefix]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyPreStart/Thms.lean
[entry]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyFwdStart/Thms.lean
[cont]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyFwdCont/Thms.lean
[moves]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyFwd/Thms.lean
[rel]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyFwd/Defs.lean
[s4]: ../../../Silmaril/SSA/KrishnaswamiFreeShown/Thread/PoolLazyS4/Defs.lean
[standard]: standard-lazy-back.md
[guard]: krishnaswami-forward-guard.md
[cases]: ../../../tests/ssa/free-shown/Cases.lean
[clients]: ../../../tests/ssa/free-shown/Clients.lean
[map]: ../../../tests/ssa/free-shown/e2a996fe.tsv
[inputs]: ../../../tests/ssa/free-shown/inputs.tsv
[check]: ../../../tests/ssa/free-shown/check_source.py
[replay]: ../../../tests/ssa/free-shown/Replay.lean
