# Standard pool laws for the original determinacy judgment

Import [`Silmaril.SSA.RunCong.StandardAssembly.Thms`][api].
`SSA.SC.Std.satOrder_std_single b` proves
`(poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b` for either flag
over any infinite name type with decidable equality. The theorem
is also available in `SSA.Designated.SC.Std`.

Use it with an instance of `SSA.RunOrder.Ref.CLaw` whose typing
premises satisfy the original `CJudg.ValidOrder`. Supply run validity
of both regions at the specified exit stoup. The result is their
`CEqRegRuns` equation. To supply the enabled-law premise of
`CDerOn.soundOrder_std`, pass `fun b _ => satOrder_std_single b`.
The remaining hypotheses of that soundness theorem are unchanged.

## How the premises are discharged

Silmaril combined these results on 2026-12-17. The
[corrected assembly](krishnaswami-pool-runs-law.md) is by
[Neel Krishnaswami][notice], `lean/SSA/SC/Std/SoundRunsOrder.lean`
at `09a15d4ccecb905ab16935211bb858940ddeeda6`.

* The [standard fork laws](run-fork-order.md) give fork-join, fork-first and fork-past.
* Krishnaswami’s `poolRoLawsTrees_std` and `roEndsTot_std` give the
  three read-only laws. Discard uses refinement to a return at any
  part with a start. The first cut alone would be insufficient.
* The [standard heap and observation laws](standard-laws-on-runs.md)
  give the remaining pointwise comparisons through
  `PoolRelRuns.Reg.equivRet`.

This result uses the judgment in which determinacy has a single
witness. There is no change of judgment, additional program guard
or premise about the superseded discard rule. Satisfaction of
the law family alone does not enable all calculus rules.

## Checks

The [client][client] applies one law and supplies the law premise
to standard soundness. The [audit][audit] checks the owner, original
judgment, dependencies and transitive axioms.

```sh
m=Silmaril.SSA.RunCong.StandardAssembly.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/standard-assembly/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/standard-assembly/Audit.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/RunCong/StandardAssembly/Thms.lean
[client]: ../../../../tests/ssa/standard-assembly/Client.lean
[audit]: ../../../../tests/ssa/standard-assembly/Audit.lean
