# SC observer scripts and one-way token exclusion

[Neel Krishnaswami][notice] proved the results in the five thread
modules below in *ssa-v2*. They address the third reading of
`notes/concurrent/refinement.md` §4.15. They let a selected root
return, replay the observer's history up to a finite endpoint and
rule out disclosure of certain reserved names. The independent
Silmaril proofs [at a reachable cut][cut] give a different account
of the sets of thread ids and fresh entries.

Import [`Silmaril.SSA.KrishnaswamiPoolScript.Thms`][all]. The current
declarations are available in `SSA.SC.Pool` and `SSA.Pool`.
The [manifest][table] records source paths and SHA-256 digests for
each change to the five modules and `lean/SSA/SC.lean`.

| Author revision | Changes since the preceding release |
| --- | --- |
| `289d585a765bc1737371ed5ef57352dee26cf747` | Four imports and 70 declarations, including instances. The Lean baseline is `ff77e9047eafd3ef8dc127ac841d28152639861d`. |
| `e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f` | Adds `PoolUnifSecret` with five theorems and strengthens `Script.replay`. All five thread files remain unchanged through `60339516e2b6f1faa0aac140207081adfca4c53e`. |

For the later finite cut of a loop into readings beside a resuming
environment, see [SC pool rounds](krishnaswami-pool-rounds.md).

## One-way exclusion across a result

[PoolSidesOne][sides] implements X-one. Take a known cut with
reservation `D`, a selection `A ⊆ D`, [token support and fixed
keys][t0] (F and F⁺), and the world support law W1.
`SidesOne.reach_init` requires that at **every reachable state** each
thread at a return tree has its id in `D`. Such an id may be selected.
At the given endpoint the theorem supplies an extended selection
and an outside set. Every newly selected id is fresh for `D`.

The [invariant][one] bounds the outbox ids by `D`. Selected live
parts avoid outside keys. For a lock outside the forbidden set,
**every** model of its formula avoids those keys. For a thread
entry there is an alternative. A fresh selected running thread
can still have its separate token in the pool. Fit prevents the
observer from using the same token to stop that thread.

The [client][client] derives the return premise at any reachable cut
of a fitting valid singleton from the root id. It also applies
Silmaril's independent `RoundSides.Cut.valid_cut` on a specific
suffix. The two conclusions concern the same endpoint. The author's
reachability theorem leaves the final sets existential. In
`SidesOne.step_thr` the actor's side grows by the **entire** set
of fresh names `B`, which can include heap addresses. The
independent theorem computes its sets from the actors and table
allocations on the suffix and gives an exclusion for separate run
tokens as well. The client does not equate the two sets of witnesses.
The [untyped child example][bad] violates the reserved-id premise.

## What a script replays

[PoolScript][script] supplies the history part of T1.
An [event][history] records the fresh names, label, acceptance flag
and resulting observer part. The script environment stores the
history and permits extensions by histories in `H` up to a permutation
fixing `G`. The learned set can be larger than the fresh set.
`Script.hists_ok` and `Env.script_named` give a named environment
for a named observer started in a supported state. `Script.Ok.anti`
allows restriction to a smaller language.

Both replay theorems take a generated history at the initial state,
a finite native run and the observer law that made names are learned.
Both preserve the **final reservation and pool** and produce an
extended history generated at the actual final observer state.
The script uses that history as its own final state.

| Interface | When are the script parameters chosen? |
| --- | --- |
| [`SSA.V289d585a.SC.Pool.Script.replay`][old] and `SSA.V289d585a.Pool.Script.replay` | Fix `G,H` first. The resulting history can depend on them. |
| `SSA.SC.Pool.Script.replay` and `SSA.Pool.Script.replay` | Choose one extended history **before** `G,H`. Every script admitting all its prefixes can replay to the same endpoint. |

The earlier header imports the shared definitions and the updated
interface. Only the earlier replay theorem needs a versioned name.
In particular, `replay_prefixes` in the client chooses `H` to be
exactly the prefixes of the resulting history. The author uses
`Script.reach_snoc` to recover the last observer move even when
more pool steps followed it. This extracts a reachable predecessor
and a native move. It does not identify that move's immediate
successor with the final pool.

## Reserved names and round comparisons

[The amended S2 bound](krishnaswami-unif-prefix.md) uses a single
generated history to test both real moves and later script probes.
It also explains the scope of the lazy environment (L2).

* [PoolNamesMade][made] proves the support bound (N) under W1,
  `NoInvent`, persistence of each action and the specified safety
  hypotheses. For a sound run, assume the pool starts supported
  away from a reserved set `U`, and the observer uses names of
  `U` in a label only if they occur among the names given by the
  pool. The pool remains supported away from `U`. No next native
  move can give a name in `U`.
* [PoolUnifSecret][secret] transfers non-disclosure through
  `LeR`. The initial **target** pool must be supported away from
  `U`. The conclusion bounds the names given on a fitting move of
  the **source**. The theorem assumes the observer restriction. `EquivRet.round_given_apart` uses support of the
  target code, the image of the argument, the resource, id, table
  and optional token. The client derives disjointness for the
  entire source label using the observer restriction.
* [PoolUnifSwap][swap] compares two remapped source rounds under
  the round equivalence premise, support of the map and invariance
  of the initial domain. The permutation must fix the support
  parameter, image and resource. The permuted argument must still
  be supported in the round reservation.

These results provide no general infinite marked execution or
complete implementation of T2–T5. In particular the full
[uniformity rule][uniform] retains `hU` when enabled.

## Check the release

```sh
k=Silmaril.SSA.KrishnaswamiPoolScript.Thms
t=tests/ssa/krishnaswami
make check CHECK_TARGETS="+$k +Silmaril.SSA.RoundSidesCut.Thms +Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms"
lake env lean --run "$t/ClosureAudit.lean" 6 KrishnaswamiPoolScript
lake env leanchecker --fresh "$k"
d=$(mktemp -d)
lake env lean -R "$t" -DautoImplicit=false -DwarningAsError=true -o "$d/PoolScript.olean" "$t/PoolScript.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh PoolScript' sh "$d"
node "$t/check_docs.cjs"
```

The sixth header preserves the earlier replay. For the optional
[comparison][runner], supply a local *ssa-v2* checkout containing
both pins or files arranged as `REVISION/SOURCE_PATH` beneath one
directory. It verifies all eight digests, checks both spellings
of 76 declarations and re-elaborates the original bodies against
the public dependencies. The [Lean comparison][audit] checks 166
source constants and 56 forwarding proofs, including both copies
of a generated equation. It accounts for proof namespaces, generated
binder scopes and reductions of pair and table projections.

```sh
lake env python3 tests/ssa/krishnaswami/check_pool_script.py "$SSA_V2_CHECKOUT"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#sc-scripts-and-one-way-token-exclusion
[all]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thms.lean
[table]: delta-pool-script.tsv
[t0]: krishnaswami-pool-sides.md
[cut]: comparisons/round-sides.md#starting-at-a-reachable-cut
[bad]: comparisons/round-sides.md#why-the-return-matters
[one]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolSidesOne/Defs.lean
[sides]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolSidesOne/Thms.lean
[script]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolScript/Thms.lean
[history]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolScript/Defs.lean
[old]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/Replay289/Thms.lean
[made]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolNamesMade/Thms.lean
[secret]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolUnifSecret/Thms.lean
[swap]: ../../../Silmaril/SSA/KrishnaswamiPoolScript/Thread/PoolUnifSwap/Thms.lean
[uniform]: comparisons/krishnaswami-fix-unif-runs.md
[client]: ../../../tests/ssa/krishnaswami/PoolScript.lean
[runner]: ../../../tests/ssa/krishnaswami/check_pool_script.py
[audit]: ../../../tests/ssa/krishnaswami/PoolScriptAudit.lean
