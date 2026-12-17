# From hereditary total safety to a closed SC scheduler triple

[**Neel Krishnaswami**][notice] defined the pool invariant and proved the
end theorem (P7) in *ssa-v2*, `notes/concurrent/total-runs.md` §10.4.2.
This release ports his seven Lean modules. Silmaril supplies the header
split, name adaptations, [clients][client] and checks. The independent
[`SSA.TotalRuns.Hereditary` work](comparisons/hereditary-end.md) on open and closed pools is separate
from these proofs.

## Which theorem should I use?

Import [`Silmaril.SSA.KrishnaswamiHereditaryEnd.Thms`][api].

| Input | Public theorem | Obligations |
| --- | --- | --- |
| A closed region in the standard heap model | [`SSA.SC.Std.scTotCl_run_tripleTotal_std`][std] | Hereditary region validity. Every physical input in `Pre` satisfies the entry assertion with empty thread resources and `Obs.obs ⊤ ∅`. The exit assertion separates that same obligation from the result assertion. |
| A closed region in a designated model | [`SSA.Ref.scTotCl_run_tripleTotal`][reg] | The same entry and exit conditions. Supply equivariance, no invention of names, W1, locality of every action and absence of blocked primitive actions. |
| A thread tree | [`SSA.SC.Pool.TotCl.run_tripleTotal`][pool] | W1, persistence of every action, equivariance, no invention of names, permutation stability of formula semantics, absence of blocked primitive actions and finite name support for the result post. At each input heap choose a reservation covering its support and prove `TotCl` for `retPost True`, an empty stop post, top ceiling and empty lockset. |
| Only a partial triple is needed | [`SSA.SC.Pool.validRuns_run_triple`][runs] | Equivariance, no invention of names, W1, a supported result post and `ValidRuns` with that constant post and empty stop post at each input. No hereditary premise. |

The total conclusion concerns `run (St.init (Tree.forget c))` on the
physical scheduler. In every compatible frame it excludes faults,
divergence and blocking. Exits satisfy the framed `Machine.plus` post.
For regions the post is `Machine.plus (exitPostT Q)`. No fairness or
`Nonempty Fml` assumption is needed. The nonblocking premise
`M.step a w ≠ some ∅` still allows `none` for a faulty primitive.
Run validity excludes reachable faults separately.

## How the proof works

Names below are in `SSA.SC.Pool`. See the [declaration index][names]
for each header and the two private proof helpers.

- [`sound_all`][sound] combines per-thread run validity and compatible
  stop posts in a known, fitting pool. The environment may move.
  `Known.split_rest` peels off one thread for induction on the pool size.
- [`ThrPost`, `ClAt` and `GoodCl`][inv] track each thread's ordinal stage,
  held levels, run token and permitted exits. A thread may know fewer
  names than the pool. Free locks, stopped children, the outbox and
  the residual part contain no held lock.
- [`GoodCl.step`][step] decreases the multiset of stages when the
  selected thread has a total step at a lower stage. Fork can replace
  one stage by two smaller ones. [`GoodCl.waits` and `GoodCl.not_dead`][dead]
  exclude a cycle of waits by descent on levels when every thread has
  a total unfolding and the environment holds no lock.
- [`GoodCl.quiet`][pool] also handles a thread whose stage is justified
  by refinement of a prefix. Replace that thread by the upper composite
  at a lower stage, enlarging the reservation. [`DivAt.more` and
  `StuckAt.more`][runs] transport potential bad outcomes, allowing a
  permutation of the final environment state. For a still environment
  the state is unchanged. The induction excludes both outcomes.
- The closed scheduler bridges turn this result into totality.
  `validRuns_run_triple` supplies the partial post, including the
  nominal representative of the exit and the original frame.

**Scope.** `GoodCl.sound` allows general environments. `GoodCl.quiet`
requires `Env.still`, `NoHeld` on its part, `Known` and `Fits`.
This increment alone does not prove the proposed open-environment
`TotCl.not_divAt`, unrestricted hereditary read-only strengthening,
soundness by induction in the hereditary calculus (P6), or RA adequacy.
The [preceding laws][laws] and the [two closures][closures] have
different hypotheses from the closed end theorem. Decision 76 selected
the hereditary closure. Section 10.4.1 at `cceab22` was still a proof
on paper. Section 10.4.2 at `2cf150ea` ties the four outstanding steps
to the modules above.

Krishnaswami subsequently proved `TotCl.not_divAt` for a single
thread with `Start`, `Fits` and a compatible stop post, and
read-only rules requiring `HasStart` and `NoLockset`, at `0a48f25ba051d6a242a71b95bc0ab562d7694c2e`
(`lean/SSA/SC/Thread/PoolTotClDiv.lean` and `Conc/TotClRo.lean`).
Those later proofs are outside this release.

## Reproduce

The [named clients][client] exercise both interfaces.
`joinedAt` enlarges the upper reservation of Krishnaswami's N6 fork/join.
`joinedTotal` proves the framed scheduler triple preserving a zero cell
even though no threadwise partial post works there. `regionTotal` uses
a closed return with a top obligation and a nonempty precondition.

[`allocationTotal`](../../../tests/ssa/hereditary-end/Allocation.lean)
types the constant exit in total mode, transports its precise
`lty7` contract along Krishnaswami’s allocation/read/free equation
with `CEqRegRuns.totCl`, then applies the standard end theorem.
The precondition is the empty heap. `allocationOwned` characterizes
`exitPostT post7` exactly. The value is 7 and the reported heap and
tokens are empty. `allocationPhysical` proves that
`Machine.plus (exitPostT post7)` accepts 7 with **any** physical heap,
since the empty heap is a subheap of every heap. Even with an empty
caller frame the triple alone cannot establish that the whole final
heap is empty. This describes the postcondition. It does not assert
that every such heap is reachable.

The triple quantifies over compatible frames. Either equation flag
works. The derivations disallow `fixUnif`, discharging the conditional
uniformity premise of `CDerOn.totCl_std` and `CEq.sound_std`.

```sh
m=Silmaril.SSA.KrishnaswamiHereditaryEnd.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.Closed.Examples.Thms \
+Silmaril.SSA.KrishnaswamiTotalClosures.Thms +Silmaril.SSA.KrishnaswamiHereditaryLaws.Thms \
+Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/hereditary-end/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/hereditary-end/Allocation.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/total-closures/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/HereditaryLaws.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/hereditary-end/Owners.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 7 KrishnaswamiHereditaryEnd
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

## Source inventory

The [12-path delta][delta] from `591017e03a909f2d0ec8b767a7da46ed71f07c9d`
to its child `2cf150eaba886f3be0bd3ebb420418dd3dac3aef` includes the
seven additions under `lean/SSA/SC/`, the SC root imports, layout and
three notes files. Hashes are SHA-256 of the indicated revision's bytes.
Its Git trees are `5c9dc77a1bb84fab0cc336793da73520e7cbdd35` for
`lean/` and `e748c861f2247791e2f093d964042e33e8e04417` for `notes/`.

Both structures, both definitions and all 29 public theorems retain
Krishnaswami's names. The anonymous module prefix of each private
helper follows its proof file. Earlier public identities include
`SSA.Pool.Env`, `SSA.Machine.SafeDTFRev`, the designated model and
`SSA.Std.sigD16`. The new umbrella exports the seven additions, leaving
earlier releases unchanged.

The comparison against the original Lean 4.34 sources covers all 35
types, both structure constructors, both definition bodies and all
31 proof bodies. Besides the released names and proof aliases, the
comparison accounts for definitionally equal finite-set operations
and nominal instances on the unit type. Re-elaborating the unsplit
modules against the released imports also checks the generated
declarations. The [ownership test](../../../tests/ssa/hereditary-end/Owners.lean)
checks that each public theorem forwards to a proof of the same type.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[client]: ../../../tests/ssa/hereditary-end/Client.lean
[api]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Std/TotClEnd/Thms.lean
[reg]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Conc/TotClEnd/Thms.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTotClEnd/Thms.lean
[runs]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTripleRuns/Thms.lean
[sound]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolSoundAll/Thms.lean
[inv]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTotClInv/Defs.lean
[step]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTotClInv/Thms.lean
[dead]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTotClDead/Thms.lean
[laws]: krishnaswami-hereditary-laws.md
[closures]: krishnaswami-total-closures.md
[names]: hereditary-end-names.tsv
[delta]: delta-hereditary-end.tsv
