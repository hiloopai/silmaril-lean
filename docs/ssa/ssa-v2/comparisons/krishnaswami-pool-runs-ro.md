# When can a read-only computation be discarded?

A read-only SC tree is equivalent on runs to **a return or bottom** at
the given part and reservation. Evaluating it twice or exchanging it
with another independent read-only tree preserves the comparison.
To omit it before an arbitrary continuation, the corrected discard
law requires the **return** case. Otherwise omission can turn
divergence into a completed run.
See [the historical lock counterexample and exact discard criterion](discard-on-runs.md)
for a continuation that distinguishes the two cases.

[Neel Krishnaswami][credit] states and proves these results in
*ssa-v2*, `notes/concurrent/invariant-safety.md` §7.10 (E3, L23)
and `notes/concurrent/refinement.md` §4.15. Silmaril adapted his
four Lean modules at `af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`
on 17 December 2026. The [umbrella][all] exports the original
spellings. Earlier releases are unchanged.

## Reversing the comparison

Fix known names `D` and an owned part `p`. The order `Pool.LeRet`
compares runs with an empty principal stop post. Its two directions
give `Pool.EquivRet`. The [read-only predicate][ro] requires **one**
return bound for all fitting observers, or a bottom bound.

- `LeRet.ret_conv` reverses a return bound using W1 and equivariance
  of the machine and the interpretation of formulas. Freeze the
  observer's moves without changing its state or frame. The bound
  can then be realized by pool steps. The proof matches observations
  before and after the return.
- `LeRet.div_of_le_bot` gives autonomous pool divergence at **each**
  fitting start with a reservation extending `D`. With observer
  moves disabled, a failure to diverge would yield a completed run
  or reachable deadlock, neither possible below bottom.
  `LeRet.bot_conv` reverses the bound. Neither theorem requires
  extra machine laws.

Neither converse assumes that a fitting start exists. To exclude the
bottom case, it suffices to exhibit **one** fitting start at which
autonomous divergence is impossible. See the [client][client].
Parts with [no fitting start](fitting-effect-starts.md) need separate
care when extracting a value.

## Using the laws

The three laws compare two run-valid endpoints with arbitrary returns
and no principal stop. Duplication and commutation use a supported
continuation on pairs. The comparison is at one owned part. It does
not require a common return value across parts.

| Source file under `lean/SSA/SC/` | Public header and use |
| --- | --- |
| `Thread/EffRConv.lean` | [Return and bottom converses][conv], `RoR.equiv` and `RoR.of_equiv`. |
| `Thread/EffRLaws.lean` | [Continuation and tree laws][laws]. `LeRet.sreach_bind` reaches the selected continuation. `ValidRuns.of_bind_ret` extracts its validity for supported constant posts. `EquivRet.discard_roR`, `duplicate_roR` and `commute_roR` use sequencing congruence. |
| `Conc/EqPoolRunsRo.lean` | [`SSA.Ref.poolRoLawsTrees`][model] constructs the corrected record from machine equivariance, no invention of names, W1 and locality. |
| `Std/EqPoolRunsRo.lean` | [`SSA.SC.Std.poolRoLawsTrees_std`][std] supplies that record for the standard heap on any infinite type of names with decidable equality. |

The thread declarations are also available under `SSA.Pool`.
For [satisfaction of the region laws][assembly], supply the tree
record to `poolRoLawsOrder` together with `RoEndsTot`. The latter
provides a return bound at a fitting start from the total region
typing and its read-only effect. These four modules discharge the
tree argument. They do not prove the other premises of
`satOrder_std_ofTrees` or identify semantic comparison with derivability.

## Reproduce

```lean
module
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms

example : SSA.Ref.PoolRoLawsTrees (SSA.Designated.SC.Std.thr ℕ) :=
  SSA.SC.Std.poolRoLawsTrees_std
```

The [client][client] checks the 31 source declarations and their
aliases, excludes the superseded record from the import, and instantiates
the standard satisfaction theorem at either flag.

```sh
m=Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/PoolRunsRo.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiPoolRunsRo
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[all]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Thms.lean
[conv]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Thread/EffRConv/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Thread/EffRLaws/Thms.lean
[model]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Conc/EqPoolRunsRo/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsRo/Std/EqPoolRunsRo/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/PoolRunsRo.lean
[ro]: ../../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffR/Defs.lean
[assembly]: krishnaswami-pool-runs-law.md
